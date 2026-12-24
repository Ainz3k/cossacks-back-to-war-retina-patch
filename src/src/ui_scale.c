#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <emmintrin.h>
#include "dd.h"
#include "ddsurface.h"
#include "config.h"
#include "hook.h"
#include "opengl_utils.h"
#include "openglshader.h"
#include "ui_scale.h"

#define GI(a) (*(volatile int*)(a))
#define GB(a) (*(volatile BYTE*)(a))

/* Addresses inside dmcr.exe 1.35, only used after uis_init() verified the code around them */
#define REAL_LX      0x694E08
#define REAL_LY      0x694E04
#define MINI_LX      0xAFD968
#define MINI_LY      0xAFD964
#define NO_TEXT      0x10260F2
#define SCREEN_PTR   0x6955FC
#define SCREEN_PITCH 0x694530
#define MOUSE_X      0x71CD14
#define MOUSE_Y      0x71CD18
#define MINI_X       0xAFD948
#define MINI_Y       0xAFD94C
#define MENU_OPEN    0x10260F1
#define MENU_ITEM0   0xAFC512
#define MENU_BASE_X  0xAFC50A
#define REPLAY_MODE  0x8FBB80
#define HINT_Y       0x713300
#define HINT_TIME    0x712EF8
#define HINT_TIMES   0x713308
#define HINT_EXTRA   0x62BB90

typedef struct
{
    RECT src;       /* in game pixels */
    float ax, ay;   /* point that stays in place */
    float dx, dy;   /* additional shift */
    float k;
} OVERLAY;

#define MAX_OVERLAYS 20
#define BAR 28      /* resource bar with its shadow */
#define BAR_SOLID 22 /* without the shadow */
#define CUR 64      /* half size of the cursor picture */

static BOOL g_ready;
static volatile LONG g_scale = 100;
static BOOL g_auto;     /* the scale follows the resolution */
static int auto_scale();
static int g_notch_width, g_arrow_y = 55;
static CRITICAL_SECTION g_cs;

/* everything below is protected by g_cs */
static int g_w, g_h;
static BYTE* g_world;   /* map only */
static BYTE* g_frame;   /* interface on a plain KEY background, no cursor */
static BYTE* g_show;    /* g_frame without the letters that are drawn separately */
static BYTE* g_full;    /* map and interface like the game would show them */
static BYTE* g_base;    /* map and interface parts that are not moved */
static BYTE g_cursor[CUR * 2 * CUR * 2];
static DWORD g_modal_tick;
static BOOL g_hint;       /* what was drawn in this picture */
static int g_hint_rows;
static BOOL g_have_world, g_keyed, g_world_new, g_published;
static int skip_key(int y, int x, int r);
static BOOL g_menu_gl, g_menu_plain;
static BOOL g_menu;       /* the main menu with its pages is shown, not the map */
static DWORD g_game_tick; /* last picture of the map */
static unsigned g_menu_sum;
static DWORD g_frame_tick, g_seq;
static OVERLAY g_ov[MAX_OVERLAYS];
static int g_n;
static RECT g_panel_cur, g_panel, g_chat;
static DWORD g_chat_tick;
static BOOL g_dragging, g_drag_scaled;
static OVERLAY g_drag;
static volatile LONG g_raw_x, g_raw_y;
/* closer look at the map: g_vx/g_vy is the upper left game pixel that is visible */
static float g_zoom = 1.0f, g_zoom_to = 1.0f, g_zoom_max = 2.5f, g_vx, g_vy;
static BOOL g_modal, g_zoom_ok, g_view_moved;
static LARGE_INTEGER g_last_move;
#define EDGE 6          /* the game scrolls when the mouse is closer than this */
#define EDGE_BOTTOM 12

typedef void(__cdecl* VOIDPROC)(void);
typedef void(__cdecl* FRAMEPROC)(int, int, int, int);
static VOIDPROC org_hints = (VOIDPROC)0x485F63;
static VOIDPROC org_orders = (VOIDPROC)0x576337;
static VOIDPROC org_cursor = (VOIDPROC)0x4C5777;
static VOIDPROC org_show_cursor = (VOIDPROC)0x4C5A2A;
static VOIDPROC org_move_cursor = (VOIDPROC)0x4C59E3;
static VOIDPROC org_escape = (VOIDPROC)0x4CC6CF;
static void(__cdecl* org_rect)(int, int, int, int, int) = (void*)0x401222;
static VOIDPROC org_flip = (VOIDPROC)0x45F964;
typedef void(__thiscall* THISPROC)(void*);
static THISPROC org_ground = (THISPROC)0x4C8C00;
static FRAMEPROC org_std_rect = (FRAMEPROC)0x474064;
static FRAMEPROC org_left_rect = (FRAMEPROC)0x474102;
static FRAMEPROC org_right_rect = (FRAMEPROC)0x474134;

/* Width of the camera housing on a screen 2880 pixels wide. -1: every screen of a MacBook with a housing has
   nearly the same proportions, and no other screen has them */
static int notch()
{
    float r = g_ddraw.height ? (float)g_ddraw.width / g_ddraw.height : 0;
    return g_notch_width >= 0 ? g_notch_width : r > 1.53f && r < 1.555f ? 400 : 0;
}
static float notch_h() { return notch() ? g_ddraw.height * 64.0f / 1864.0f : 0.0f; }
/* the housing itself ends a little above the area macOS keeps free */
static float arrow_y() { return notch_h() * g_arrow_y / 64.0f; }
static float notch_w() { return notch() * (float)g_ddraw.width / 2880.0f; }

static BOOL screen_ok()
{
    int w = g_ddraw.width, h = g_ddraw.height;
    return w >= 1280 && h >= 700 && GI(REAL_LX) == w && GI(REAL_LY) == h && GI(SCREEN_PTR) && GI(SCREEN_PITCH) >= w;
}

static void refresh_mouse();
static BOOL active();
static BOOL zoomed();

/* ---- The interface is drawn on a background of one colour that nothing else uses ----
   Shadows look the background up in tables of the game. For the background colour these
   tables get special entries, so every shadow leaves a mark with its strength. */
#define KEY 253         /* pure magenta */
#define MARKS 8
#define FOG 0x699604    /* [36][256] darker with every row */
#define FOG_ROWS 36

static const BYTE g_marks[MARKS] = { 203, 207, 219, 240, 241, 242, 243, 244 }; /* shades of the ground, not used by the interface */
static BYTE g_mark_of[256];             /* colour -> number of the mark + 1 */
static BYTE g_mark_row[MARKS];          /* row of the game's table with the same strength */
static BYTE g_fog_copy[FOG_ROWS][256];  /* original table */
static BOOL g_tables_changed;

static const struct { DWORD addr; int rows; BOOL blend; } g_tables[] =
{
    { 0x697604, 32, FALSE }, { 0x6FB71C, 32, FALSE }, { 0x6F3B14, 32, FALSE }, { 0x6F5B14, 32, FALSE }, { 0x6F7B14, 32, FALSE },
    { 0x69BA04, 256, TRUE }, { 0x6ABA04, 256, TRUE }, { 0x6D3B14, 256, TRUE }, { 0x6E3B14, 256, TRUE },
};
#define TABLES (sizeof(g_tables) / sizeof(g_tables[0]))
static BYTE g_col_copy[TABLES][256], g_row_copy[TABLES][256];

static float mark_light(int i) { return (i + 1) / (MARKS + 1.0f); }

static int mark_for(float light)
{
    int i = (int)(light * (MARKS + 1) + 0.5f) - 1;
    return i >= MARKS ? KEY : g_marks[max(i, 0)];
}

static void change_tables()
{
    BYTE* fog = (BYTE*)FOG;
    const BYTE* pal = (const BYTE*)0x694550;
    float light[FOG_ROWS];

    if (g_tables_changed)
        return;

    memcpy(g_fog_copy, fog, sizeof(g_fog_copy));

    for (int l = 0; l < FOG_ROWS; l++)
    {
        int a = 0, b = 0;
        for (int c = 96; c < 128; c++) /* greys and browns */
        {
            const BYTE* o = pal + c * 4, *n = pal + g_fog_copy[l][c] * 4;
            a += o[0] + o[1] + o[2];
            b += n[0] + n[1] + n[2];
        }
        light[l] = a > 1000 ? min((float)b / a, 1.0f) : max(1.0f - l / 32.0f, 0.0f);
    }

    memset(g_mark_of, 0, sizeof(g_mark_of));
    for (int i = 0; i < MARKS; i++)
    {
        float best = 9;
        g_mark_of[g_marks[i]] = i + 1;
        for (int l = 0; l < FOG_ROWS; l++)
        {
            float d = fabsf(light[l] - mark_light(i));
            if (d < best) { best = d; g_mark_row[i] = l; }
        }
    }

    for (int l = 0; l < FOG_ROWS; l++)
    {
        fog[l * 256 + KEY] = mark_for(light[l]);
        for (int i = 0; i < MARKS; i++) /* shadow on a shadow */
            fog[l * 256 + g_marks[i]] = light[l] > 0.97f ? g_marks[i] : mark_for(min(light[l] * mark_light(i), 0.9f));
    }

    for (int t = 0; t < TABLES; t++)
    {
        BYTE* p = (BYTE*)g_tables[t].addr;
        for (int r = 0; r < g_tables[t].rows; r++)
        {
            g_col_copy[t][r] = p[r * 256 + KEY];
            p[r * 256 + KEY] = g_tables[t].blend ? r : r >= 12 ? p[r * 256 + 104] : KEY;
        }
        if (g_tables[t].blend)
        {
            memcpy(g_row_copy[t], p + KEY * 256, 256);
            for (int c = 0; c < 256; c++) p[KEY * 256 + c] = c;
        }
    }

    g_tables_changed = TRUE;
}

static void restore_tables()
{
    BYTE* fog = (BYTE*)FOG;

    if (!g_tables_changed)
        return;

    for (int l = 0; l < FOG_ROWS; l++)
    {
        fog[l * 256 + KEY] = g_fog_copy[l][KEY];
        for (int i = 0; i < MARKS; i++)
            fog[l * 256 + g_marks[i]] = g_fog_copy[l][g_marks[i]];
    }

    for (int t = 0; t < TABLES; t++)
    {
        BYTE* p = (BYTE*)g_tables[t].addr;
        if (g_tables[t].blend)
            memcpy(p + KEY * 256, g_row_copy[t], 256);
        for (int r = 0; r < g_tables[t].rows; r++)
            p[r * 256 + KEY] = g_col_copy[t][r];
    }

    g_tables_changed = FALSE;
}

/* Is there a way from x,y over marks to the background? Corners between two frames need one turn. */
static BOOL way_out(const BYTE* pic, int w, int h, int x, int y, BOOL turn)
{
    static const int dx[] = { -1, 1, 0, 0 }, dy[] = { 0, 0, -1, 1 };

    for (int d = 0; d < 4; d++)
    {
        for (int i = 1; i < 16; i++)
        {
            int px = x + dx[d] * i, py = y + dy[d] * i;
            if (px < 0 || py < 0 || px >= w || py >= h)
                break;
            BYTE c = pic[py * w + px];
            if (c == KEY)
                return TRUE;
            if (!g_mark_of[c])
                break;
            if (turn && way_out(pic, w, h, px, py, FALSE))
                return TRUE;
        }
    }
    return FALSE;
}

/* Number of the mark + 1 if this pixel is a shadow. A real pixel of that colour is surrounded by other colours. */
static int shadow_at(const BYTE* pic, int w, int h, int x, int y)
{
    int m = g_mark_of[pic[y * w + x]];
    if (!m || way_out(pic, w, h, x, y, FALSE) || way_out(pic, w, h, x, y, TRUE))
        return m;

    /* a shadow can be locked in between two frames, but it is a long strip then */
    const BYTE* row = pic + y * w;
    int l = x, r = x;
    while (l > 0 && x - l < 32 && g_mark_of[row[l - 1]]) l--;
    while (r < w - 1 && r - x < 32 && g_mark_of[row[r + 1]]) r++;
    if (r - l >= 32)
        return m;

    int t = y, b = y;
    while (t > 0 && y - t < 32 && g_mark_of[pic[(t - 1) * w + x]]) t--;
    while (b < h - 1 && b - y < 32 && g_mark_of[pic[(b + 1) * w + x]]) b++;
    return b - t >= 32 ? m : 0;
}

/* To tell a shadow from a dark part of a picture its surroundings are searched, up to 48 pixels away. The interface
   changes little from one picture to the next, so the answers are kept and only looked for again near a change. */
#define BLOCK 64
static BYTE* g_used, *g_used_old;   /* one byte for every block of 64 pixels in a row that is not plain */
static int g_used_w;                /* blocks in a row */
static BYTE* g_prev, *g_shade, *g_dirty;
static BOOL g_shade_ok;

static void find_shades()
{
    int rows = (g_h + BLOCK - 1) / BLOCK;

    memset(g_dirty, !g_shade_ok, g_used_w * rows);
    if (!g_shade_ok)
    {
        memcpy(g_prev, g_frame, g_w * g_h);
        g_shade_ok = TRUE;
    }
    else
    {
        for (int y = 0; y < g_h; y++)
        {
            const BYTE* now = g_used + y * g_used_w, *old = g_used_old + y * g_used_w;
            for (int b = 0; b < g_used_w; b++)
            {
                if (!(now[b] | old[b]))
                    continue;
                int at = y * g_w + b * BLOCK, n = min(BLOCK, g_w - b * BLOCK);
                if (memcmp(g_prev + at, g_frame + at, n) != 0)
                {
                    memcpy(g_prev + at, g_frame + at, n);
                    g_dirty[y / BLOCK * g_used_w + b] = 1;
                }
            }
        }
    }
    memcpy(g_used_old, g_used, g_used_w * g_h);

    for (int ty = 0; ty < rows; ty++)
    {
        for (int tx = 0; tx < g_used_w; tx++)
        {
            BOOL look = FALSE;
            for (int j = max(ty - 1, 0); j <= min(ty + 1, rows - 1); j++)
                for (int i = max(tx - 1, 0); i <= min(tx + 1, g_used_w - 1); i++)
                    look |= g_dirty[j * g_used_w + i];
            if (!look)
                continue;
            for (int y = ty * BLOCK; y < min((ty + 1) * BLOCK, g_h); y++)
            {
                if (!g_used[y * g_used_w + tx])
                    continue;
                for (int x = tx * BLOCK; x < min((tx + 1) * BLOCK, g_w); x++)
                    if (g_mark_of[g_frame[y * g_w + x]])
                        g_shade[y * g_w + x] = shadow_at(g_frame, g_w, g_h, x, y);
            }
        }
    }
}

static void compose()
{
    find_shades();

    for (int y = 0; y < g_h; y++)
    {
        const BYTE* f = g_frame + y * g_w;
        BYTE* o = g_full + y * g_w;
        memcpy(o, g_world + y * g_w, g_w);

        for (int x = 0; x < g_w; x++)
        {
            if (f[x] == KEY)
            {
                x = skip_key(y, x, g_w);
                if (x >= g_w)
                    break;
            }
            int m = g_mark_of[f[x]] ? g_shade[y * g_w + x] : 0;
            o[x] = m ? g_fog_copy[g_mark_row[m - 1]][o[x]] : f[x];
        }
    }
}

/* perf_log=1 in the ini file: how long the work for a picture takes, written every ten seconds */
enum { P_MAP, P_UI, P_WAIT, P_FIND, P_COMPOSE, P_TEXT, P_LAYOUT, P_BASE, P_SHOW, P_UPLOAD, P_DRAW, P_COUNT };
static BOOL g_perf;
static struct { double sum, most; int n; } g_perf_data[P_COUNT];

static double perf_now()
{
    static LARGE_INTEGER freq;
    LARGE_INTEGER t;
    if (!g_perf)
        return 0;
    if (!freq.QuadPart)
        QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&t);
    return t.QuadPart * 1000.0 / freq.QuadPart;
}

static void perf_add(int what, double start)
{
    static double last;
    if (!g_perf)
        return;
    double now = perf_now(), ms = now - start;
    g_perf_data[what].sum += ms;
    g_perf_data[what].n++;
    g_perf_data[what].most = max(g_perf_data[what].most, ms);

    if (what == P_SHOW && now - last > 10000)
    {
        static const char* names[] = { "map", "interface", "(wait", "find", "compose", "text", "layout", "rest)", "show", "upload", "draw" };
        FILE* f = last ? fopen("cossacks_perf.txt", "a") : NULL;
        if (f)
        {
            fprintf(f, "%dx%d %s:", g_w, g_h, g_menu ? "menu" : g_modal ? "window" : "game");
            for (int i = 0; i < P_COUNT; i++)
                fprintf(f, "  %s %.1f/s %.2f ms (most %.1f)", names[i], g_perf_data[i].n * 1000.0 / (now - last),
                    g_perf_data[i].n ? g_perf_data[i].sum / g_perf_data[i].n : 0, g_perf_data[i].most);
            fprintf(f, "\n");
            fclose(f);
        }
        memset(g_perf_data, 0, sizeof(g_perf_data));
        last = now;
    }
}

/* Most of g_frame is the plain background. One pass finds the blocks of 64 pixels in a row that hold anything else,
   everything after that looks only there. */
static void find_used()
{
    const __m128i key = _mm_set1_epi8((char)KEY);
    g_used_w = (g_w + BLOCK - 1) / BLOCK;

    for (int y = 0; y < g_h; y++)
    {
        const BYTE* p = g_frame + y * g_w;
        BYTE* u = g_used + y * g_used_w;
        int x = 0;
        for (; x + BLOCK <= g_w; x += BLOCK)
        {
            __m128i a = _mm_and_si128(_mm_cmpeq_epi8(_mm_loadu_si128((const __m128i*)(p + x)), key), _mm_cmpeq_epi8(_mm_loadu_si128((const __m128i*)(p + x + 16)), key));
            __m128i b = _mm_and_si128(_mm_cmpeq_epi8(_mm_loadu_si128((const __m128i*)(p + x + 32)), key), _mm_cmpeq_epi8(_mm_loadu_si128((const __m128i*)(p + x + 48)), key));
            *u++ = _mm_movemask_epi8(_mm_and_si128(a, b)) != 0xFFFF;
        }
        if (x < g_w)
        {
            BYTE used = 0;
            for (; x < g_w; x++) used |= p[x] != KEY;
            *u = used;
        }
    }
}

/* The next pixel that is not the plain background, or r */
static int skip_key(int y, int x, int r)
{
    const BYTE* p = g_frame + y * g_w, *u = g_used + y * g_used_w;
    while (x < r)
    {
        if (!u[x / BLOCK])
            x = (x / BLOCK + 1) * BLOCK;
        else
        {
            int end = min((x / BLOCK + 1) * BLOCK, r);
            while (x < end && p[x] == KEY) x++;
            if (x < end)
                return x;
        }
    }
    return r;
}

static BOOL menu_ok()
{
    int w = g_ddraw.width, h = g_ddraw.height;
    return w >= 640 && h >= 480 && w < 1280 && GI(REAL_LX) == w && GI(REAL_LY) == h && GI(SCREEN_PTR) && GI(SCREEN_PITCH) >= w
        && !g_keyed && GetTickCount() - g_game_tick > 300;
}

static void forget_text();

/* Buffers for the current resolution */
static BOOL need_buffers()
{
    if (g_w != g_ddraw.width || g_h != g_ddraw.height || !g_world)
    {
        free(g_world); free(g_frame); free(g_base); free(g_full); free(g_show); free(g_used); free(g_used_old); free(g_prev); free(g_shade); free(g_dirty);
        g_w = g_ddraw.width;
        g_h = g_ddraw.height;
        g_world = malloc(g_w * g_h);
        g_frame = malloc(g_w * g_h);
        g_base = malloc(g_w * g_h);
        g_full = malloc(g_w * g_h);
        g_show = malloc(g_w * g_h);
        g_used = malloc((g_w / BLOCK + 1) * g_h);
        g_used_old = malloc((g_w / BLOCK + 1) * g_h);
        g_prev = malloc(g_w * g_h);
        g_shade = malloc(g_w * g_h);
        g_dirty = malloc((g_w / BLOCK + 1) * (g_h / BLOCK + 1));
        g_shade_ok = FALSE;
        g_published = g_menu = FALSE;
        g_n = 0;
        forget_text();
    }
    return g_world && g_frame && g_base && g_full && g_show && g_used && g_used_old && g_prev && g_shade && g_dirty;
}

static void copy_screen(BYTE* dst)
{
    BYTE* src = (BYTE*)GI(SCREEN_PTR);
    int pitch = GI(SCREEN_PITCH);
    for (int y = 0; y < g_h; y++)
        memcpy(dst + y * g_w, src + y * pitch, g_w);
}

static void paste_screen(const BYTE* src)
{
    BYTE* dst = (BYTE*)GI(SCREEN_PTR);
    int pitch = GI(SCREEN_PITCH);
    for (int y = 0; y < g_h; y++)
        memcpy(dst + y * pitch, src + y * g_w, g_w);
}


/* ---- Text ----
   The game has large versions of its small fonts, but never uses them. Strings are remembered when they are
   drawn; in enlarged elements the small letters are taken out and the large ones are drawn in their place. */
typedef struct { short adv, w, h; BYTE* px; } GLYPH;
typedef struct { const char* name; int gp, max; GLYPH g[256]; } FONT;
/* top and bottom of the letter H, move to the right */
typedef struct { const char* game; int low, high; float l0, l1, h0, h1, shift; BOOL smooth; BOOL shade; /* gets a shadow, it lies right on the map */ } PAIR;

static FONT g_low[] = { { "romw1" }, { "romw" }, { "rom10" }, { "rom11" }, { "vinBig" }, { "romBig" }, { "MainFont" }, { "Special" }, { "fn10" } };
static FONT g_high[] = { { "romw2" }, { "romBig" }, { "rom11" }, { "vinBig" }, { "Special" }, { "fn10" } };
#define FONTS(a) (sizeof(a) / sizeof(a[0]))
/* the fonts without a larger version are enlarged with smooth outlines */
static const PAIR g_pairs[] =
{
    { "romw1", 0, 0, 2, 13, 4, 26, 0 },
    { "romw", 1, 0, 3, 14, 4, 26, 0.5f },
    { "mainfont", 6, 0, 3, 14, 4, 26, 0 },
    { "special", 7, 4, 0, 1, 0, 1, 0, TRUE },
    { "rom10", 2, 1, 3, 10, 6, 23, 0 },
    { "serif", 2, 1, 3, 10, 6, 23, 0 },
    { "fn8", 2, 1, 3, 10, 6, 23, 0 },
    { "rom11", 3, 2, 0, 1, 0, 1, 0, TRUE },
    { "rom11r", 3, 2, 0, 1, 0, 1, 0, TRUE },
    { "it_small", 3, 2, 0, 1, 0, 1, 0, TRUE },
    { "vinbig", 4, 3, 0, 1, 0, 1, 0, TRUE },
    { "rombig", 5, 1, 0, 1, 0, 1, 0, TRUE },
    { "fn10", 8, 5, 0, 1, 0, 1, 0, TRUE, TRUE },
};
#define PAIRS 13
#define LABELS 100      /* instead of a pair: names of the resources */
#define CELL 48
#define EDGE_PX 2       /* empty border around a letter in the atlas */
#define LABEL_H 18
#define ATLAS_W (CELL * 32)
#define LABEL_Y (CELL * 48) /* below the fonts */
#define ATLAS_H (LABEL_Y + 2 * (LABEL_H * 2 + 2) + 2)
static BOOL g_text_ready, g_text_failed, g_text_gl;
static DWORD* g_atlas;
static BOOL g_atlas_new;

typedef struct { short l, t, r, b, x, y; int pair, gp, off, len, color, faint; /* color -1: too faint to tell */ BOOL label; char text[124]; } STRREC;
#define MAX_REC 1500
#define ARENA (8 * 1024 * 1024)
static STRREC g_rec[MAX_REC];
static BYTE* g_arena;
static int g_nrec, g_arena_used;

static void forget_text() { g_nrec = g_arena_used = 0; }

typedef struct { short x, y, w, h; BYTE pair, ch, color, label; } LETTER;
static float g_label_rgb[3];
static BOOL g_label; /* a name written next to those that belong to the picture, it takes their colour */
#define MAX_LETTERS 6000
static LETTER g_letters[MAX_LETTERS];  /* the last one is the lowest */
static int g_nletters;

#define GPS 0x7117B8
typedef void(__cdecl* STRPROC)(int, int, const char*, BYTE*);
static STRPROC org_string;
static STRPROC org_letter = (STRPROC)0x47707C;
static int(__cdecl* char_width)(DWORD, const char*, int*) = (void*)0x476DE1;
static int(__thiscall* gp_preload)(void*, const char*) = (void*)0x47A788;
static char(__thiscall* gp_load)(void*, int) = (void*)0x47AB5B;

static int pair_of(int gp)
{
    char** names = (char**)GI(GPS + 0x20);
    if (names && gp < GI(GPS + 0x0C) && names[gp])
        for (int i = 0; i < PAIRS; i++)
            if (_stricmp(names[gp], g_pairs[i].game) == 0)
                return i;
    return -1;
}

/* Unpacks the letters: every pixel is a strength from 0 to max */
/* The oldest format: every line is a list of (skip, length, pixels), one colour without shades */
static BOOL read_old_font(FONT* f)
{
    const int* tables = (const int*)GI(GPS + 0x28);

    gp_load((void*)GPS, f->gp);
    const BYTE* table = tables ? (const BYTE*)tables[f->gp] : NULL;
    if (!table || IsBadReadPtr(table, 12 + 4 * 256) || *(int*)(table + 8) < 256)
        return FALSE;

    for (int c = 33; c < 256; c++)
    {
        GLYPH* g = &f->g[c];
        const BYTE* p = (const BYTE*)*(int*)(table + 12 + 4 * c);
        if (IsBadReadPtr(p, 4) || !(g->px = calloc(1, CELL * CELL)))
            continue;

        int lines = ((const short*)p)[1];
        g->adv = ((const short*)p)[0];
        p += 4;
        for (int y = 0; y < lines && y < 32 && !IsBadReadPtr(p, 1); y++)
        {
            int count = *p++, x = 0;
            for (int i = 0; i < count && !IsBadReadPtr(p, 2); i++)
            {
                int len = p[1];
                x += p[0];
                p += 2 + len;
                for (int k = 0; k < len; k++, x++)
                {
                    if (x >= CELL - 2 * EDGE_PX)
                        continue;
                    g->px[y * CELL + x] = 1;
                    g->w = max(g->w, x + 1);
                    g->h = max(g->h, y + 1);
                    f->max = 1;
                }
            }
        }
        if (!g->w)
        {
            free(g->px);
            g->px = NULL;
        }
    }

    return f->max > 0;
}

static BOOL read_font(FONT* f)
{
    f->gp = gp_preload((void*)GPS, f->name);
    if (f->gp < 0 || f->gp >= GI(GPS + 0x0C))
        return FALSE;

    BYTE type = GB(GI(GPS + 0x38) + f->gp);
    if ((type & 7) == 2 || (type & 7) == 3)
    {
        read_old_font(f); /* the rest works without it */
        return TRUE;
    }

    GB(GI(GPS + 0x38) + f->gp) = (type & 0xF8) | 1;
    gp_load((void*)GPS, f->gp);
    const BYTE* file = (const BYTE*)GI(GI(GPS + 0x14) + 4 * f->gp);
    if (!file || IsBadReadPtr(file, 14 + 4 * 256) || memcmp(file, "GPAK", 4) || *(WORD*)(file + 4) < 256)
        return FALSE;

    for (int c = 33; c < 256; c++)
    {
        GLYPH* g = &f->g[c];
        const BYTE* pic = file + *(DWORD*)(file + 14 + 4 * c);
        BYTE cell[CELL * CELL] = { 0 };

        if (IsBadReadPtr(pic, 23))
            continue;
        g->adv = *(short*)(pic + 8);

        for (int n = 0; n < 8 && !IsBadReadPtr(pic, 23); n++)
        {
            int dx = *(short*)(pic + 4), dy = *(short*)(pic + 6), lines = *(short*)(pic + 21), next = *(int*)pic;
            int opt = pic[16], pack = *(DWORD*)(pic + 17);
            const BYTE* data = pic + (pack & 0x3FFF) + (opt & 0x40 ? 0x4000 : 0) + (opt & 0x80 ? 0x8000 : 0);
            const BYTE* mask = pic + 23;

            BOOL half = (opt & 63) == 38; /* two pixels in a byte */
            int used = 0;

            if (half || (opt & 63) == 39)
            {
                for (int y = 0; y < lines && y < 64; y++)
                {
                    int head = *mask++, count = head & 128 ? head & 31 : head, x = 0;
                    int skip_add = (head & 192) == 192 ? 16 : 0, len_add = (head & 160) == 160 ? 16 : 0;
                    for (int i = 0; i < count; i++)
                    {
                        int skip, len;
                        if (head & 128) { skip = (*mask & 15) | skip_add; len = (*mask >> 4) | len_add; mask++; }
                        else { skip = *mask++; len = *mask++; }
                        x += skip;
                        for (int k = 0; k < len; k++, x++, used++)
                        {
                            int px = x + dx, py = y + dy;
                            int v = half ? (used & 1 ? data[used >> 1] >> 4 : data[used >> 1] & 15) * 2 : data[used];
                            if (px >= 0 && py >= 0 && px < CELL - 2 * EDGE_PX && py < CELL - 2 * EDGE_PX)
                            {
                                cell[py * CELL + px] = max(cell[py * CELL + px], v);
                                f->max = max(f->max, v);
                                g->w = max(g->w, px + 1);
                                g->h = max(g->h, py + 1);
                            }
                        }
                    }
                }
            }

            if (next == -1 || next == 0)
                break;
            pic = file + *(DWORD*)(file + 14 + 4 * c) + next;
        }

        if (g->w && (g->px = malloc(CELL * CELL)))
            memcpy(g->px, cell, CELL * CELL);
    }

    return f->max > 0 && f->g['H'].px && f->g['e'].px;
}

/* Every letter has a small offset of its own */
static int letter_offset(int gp, int c)
{
    const int* fonts = (const int*)GI(GPS + 0x44);
    return fonts && fonts[gp] ? *((const signed char*)fonts[gp] + c) : 0;
}

static BOOL text_ready()
{
    if (g_text_ready || g_text_failed)
        return g_text_ready;

    g_text_failed = TRUE;
    if (!(g_arena = malloc(ARENA)) || !(g_atlas = calloc(ATLAS_W * ATLAS_H, 4)))
        return FALSE;
    for (int i = 0; i < FONTS(g_low); i++)
        if (!read_font(&g_low[i]))
            return FALSE;
    for (int i = 0; i < FONTS(g_high); i++)
        if (!read_font(&g_high[i]))
            return FALSE;

    memset(g_atlas, 0, ATLAS_W * ATLAS_H * 4);
    for (int f = 0; f < FONTS(g_high); f++)
        for (int c = 0; c < 256; c++)
            if (g_high[f].g[c].px)
                for (int y = 0; y < CELL - 2 * EDGE_PX; y++)
                    for (int x = 0; x < CELL - 2 * EDGE_PX; x++)
                        g_atlas[(((f >> 1) * 16 + (c >> 4)) * CELL + y + EDGE_PX) * ATLAS_W + ((f & 1) * 16 + (c & 15)) * CELL + x + EDGE_PX] =
                            (DWORD)(255 * (float)g_high[f].g[c].px[y * CELL + x] / g_high[f].max) << 24 | 0xFFFFFF;

    g_text_failed = FALSE;
    return g_text_ready = TRUE;
}

static void keep_picture(const STRREC* r, BYTE* out)
{
    int pitch = GI(SCREEN_PITCH), n = r->r - r->l;
    for (int y = r->t; y < r->b; y++, out += n)
        memcpy(out, (BYTE*)GI(SCREEN_PTR) + y * pitch + r->l, n);
}

static void find_color(STRREC* r)
{
    const FONT* f = &g_low[g_pairs[r->pair].low];
    int n = r->r - r->l;
    const BYTE* before = g_arena + r->off, *after = before + n * (r->b - r->t);

    /* the colour of the strongest pixel counts for the whole string, thin letters have only weak ones */
    int best = 0, color = 0;
    for (int k = 0, x0 = r->x; k < r->len && best < f->max; k++)
    {
        const GLYPH* g = &f->g[(BYTE)r->text[k]];
        int xl = x0 - letter_offset(r->gp, (BYTE)r->text[k]);
        for (int y = 0; g->px && y < g->h; y++)
        {
            for (int x = 0; x < g->w; x++)
            {
                int sx = xl + x, sy = r->y + y, p = (sy - r->t) * n + sx - r->l;
                if (g->px[y * CELL + x] > best && sx >= r->l && sx < r->r && sy >= r->t && sy < r->b && after[p] != before[p])
                {
                    best = g->px[y * CELL + x];
                    color = after[p];
                }
            }
        }
        int one = 1;
        x0 += char_width(r->gp, &r->text[k], &one);
    }
    if (g_keyed && (g_mark_of[color] || color == KEY))
        color = 0; /* black text on the plain background */

    r->faint = color;
    r->color = best * 100 >= f->max * 85 ? color : -1;
}

static void draw_text(int x, int y, const char* text, int limit, BYTE* font, STRPROC draw)
{
    STRREC* r = NULL;
    int gp = font ? *(int*)(font + 0x14) : -1, pair = -1, n = 0;

    BOOL menu = !g_keyed && g_text_gl && menu_ok();

    if (menu)
    {
        EnterCriticalSection(&g_cs);
        menu = need_buffers();
        LeaveCriticalSection(&g_cs);
    }

    if (text && *text && gp >= 0 && gp < 4096 && (menu || (g_keyed && g_text_gl && g_scale > 120 && screen_ok())) && text_ready())
    {
        pair = pair_of(gp);
        while (n < limit && (BYTE)text[n] >= 32 && text[n] != 127) n++;

        if (pair >= 0 && n && n < 124 && (n == limit || !text[n]) && g_nrec < MAX_REC)
        {
            int w = 0, one;
            for (int i = 0; i < n; i++)
            {
                one = 1;
                w += char_width(gp, text + i, &one);
            }
            r = &g_rec[g_nrec];
            r->l = min(max(x - 3, 0), g_w); r->r = max(min(x + w + 10, g_w), r->l);
            r->t = min(max(y - 3, 0), g_h); r->b = max(min(y + CELL, g_h), r->t);
            r->x = x; r->y = y; r->pair = pair; r->gp = gp; r->len = n; r->off = g_arena_used; r->label = g_label;
            memcpy(r->text, text, n);

            int size = (r->r - r->l) * (r->b - r->t);
            if (size <= 0 || g_arena_used + size * 2 > ARENA)
                r = NULL;
            else
                keep_picture(r, g_arena + r->off);
        }
    }

    draw(x, y, text, font);

    if (r)
    {
        int size = (r->r - r->l) * (r->b - r->t);
        keep_picture(r, g_arena + r->off + size);
        if (memcmp(g_arena + r->off, g_arena + r->off + size, size) == 0)
            return; /* it was there already */
        for (int i = 0; i < g_nrec; i++)
            if (g_rec[i].x == r->x && g_rec[i].y == r->y && g_rec[i].gp == r->gp && g_rec[i].len == r->len && !memcmp(g_rec[i].text, r->text, r->len))
                g_rec[i].len = 0;
        find_color(r);
        g_arena_used += size * 2;
        g_nrec++;
    }
}

static void __cdecl my_string(int x, int y, const char* text, BYTE* font) { draw_text(x, y, text, 124, font, org_string); }
/* long texts are drawn letter by letter */
static void __cdecl my_letter(int x, int y, const char* text, BYTE* font) { draw_text(x, y, text, 1, font, org_letter); }

/* The names of the resources are part of the picture of the bar (Border.gp, picture 16, 800 pixels wide).
   The letters are separated from the dark background and drawn with smooth outlines like the text. */
#define LABEL_W 800
static BYTE g_bar[LABEL_H * LABEL_W], g_bar_clean[LABEL_H * LABEL_W], g_ink[LABEL_H * LABEL_W];
static int g_label_state; /* 1 ready, -1 not possible */

static void read_labels()
{
    const BYTE* pal = (const BYTE*)0x694550;
    char** names = (char**)GI(GPS + 0x20);
    int gp = -1;

    if (pal[113 * 4] < 200)
        return; /* the picture is still dark */

    g_label_state = -1;
    for (int i = 0; names && i < GI(GPS + 0x0C); i++)
        if (names[i] && _stricmp(names[i], "border") == 0)
            gp = i;
    const BYTE* file = gp >= 0 ? (const BYTE*)GI(GI(GPS + 0x14) + 4 * gp) : NULL;
    if (!file || IsBadReadPtr(file, 14 + 4 * 17) || memcmp(file, "GPAK", 4) || *(WORD*)(file + 4) < 17)
        return;

    const BYTE* first = file + *(DWORD*)(file + 14 + 4 * 16), *pic = first;
    memset(g_bar, KEY, sizeof(g_bar));

    for (int part = 0; part < 8 && !IsBadReadPtr(pic, 23); part++)
    {
        int dx = *(short*)(pic + 4), dy = *(short*)(pic + 6), lines = *(short*)(pic + 21), next = *(int*)pic;
        int opt = pic[16], pack = *(DWORD*)(pic + 17), size = pack >> 14 & 0x3FFFF;

        if ((opt & 63) == 42 && size > 0 && size < 100000)
        {
            const BYTE* src = pic + (pack & 0x3FFF) + (opt & 0x40 ? 0x4000 : 0) + (opt & 0x80 ? 0x8000 : 0), *mask = pic + 23;
            BYTE* data = malloc(size + 16);
            int n = 0, used = 0;

            while (data && n < size)
            {
                int bits = *src++;
                for (int i = 0; i < 8 && n < size; i++, bits >>= 1)
                {
                    if (bits & 1)
                    {
                        int w = src[0] | src[1] << 8, len = (w >> 13) + 3, back = (w & 0x1FFF) + 1;
                        src += 2;
                        for (; len && n < size; len--, n++)
                            data[n] = n >= back ? data[n - back] : 0;
                    }
                    else
                        data[n++] = *src++;
                }
            }

            for (int y = 0; data && y < lines; y++)
            {
                int head = *mask++, count = head & 128 ? head & 31 : head, x = dx;
                int skip_add = (head & 192) == 192 ? 16 : 0, len_add = (head & 160) == 160 ? 16 : 0;
                for (int i = 0; i < count; i++)
                {
                    int skip, len;
                    if (head & 128) { skip = (*mask & 15) | skip_add; len = (*mask >> 4) | len_add; mask++; }
                    else { skip = *mask++; len = *mask++; }
                    x += skip;
                    for (; len; len--, x++, used++)
                        if (x >= 0 && x < LABEL_W && y + dy >= 0 && y + dy < LABEL_H && used < size)
                            g_bar[(y + dy) * LABEL_W + x] = data[used];
                }
            }
            free(data);
        }

        if (next == -1 || next == 0)
            break;
        pic = first + next;
    }

    for (int x = 0; x < LABEL_W; x++)
    {
        BOOL line = TRUE;
        for (int y = 0; y < LABEL_H; y++)
        {
            const BYTE* c = pal + g_bar[y * LABEL_W + x] * 4;
            int v = ((c[0] * 299 + c[1] * 587 + c[2] * 114) / 1000 - 55) * 255 / 110;
            BOOL in = y >= 5 && y < 17 && x >= 5 && x < 795 && (x < 384 || x >= 416) && g_bar[y * LABEL_W + x] != KEY;
            g_ink[y * LABEL_W + x] = in ? min(max(v, 0), 255) : 0;
            if (y >= 6 && y < 16 && g_ink[y * LABEL_W + x] < 40) line = FALSE;
        }
        for (int y = 0; line && y < LABEL_H; y++) /* lines between the resources stay */
            g_ink[y * LABEL_W + x] = 0;
    }

    int row[LABEL_H][3] = { { 0 } }, found = 0, last = -1;
    for (int y = 0; y < LABEL_H; y++)
    {
        int sum[3] = { 0 }, n = 0;
        for (int x = 0; x < LABEL_W; x++)
        {
            if (g_ink[y * LABEL_W + x] < 180) continue;
            const BYTE* c = pal + g_bar[y * LABEL_W + x] * 4;
            for (int k = 0; k < 3; k++) sum[k] += c[k];
            n++;
        }
        if (n > 5)
        {
            for (int k = 0; k < 3; k++) row[y][k] = sum[k] / n;
            if (last < 0) for (int j = 0; j < y; j++) memcpy(row[j], row[y], sizeof(row[y]));
            last = y;
            found += n;
        }
        else if (last >= 0)
            memcpy(row[y], row[last], sizeof(row[y]));
    }
    if (found < 100)
        return;

    /* The letters look like the large font. Only used if every letter of the picture is the expected one,
       a translated game keeps its picture. */
    static const char words[] = "WOOD:FOOD:STONE:GOLD:IRON:COAL:";
    struct { int l, t, r, b; } box[40];
    int n = 0;
    for (int x = 0; x < LABEL_W && n < 40; x++)
    {
        int t = LABEL_H, b = 0;
        for (int y = 0; y < LABEL_H; y++)
            if (g_ink[y * LABEL_W + x] > 89) { t = min(t, y); b = max(b, y + 1); }
        if (!b)
            continue;
        if (n && box[n - 1].r == x)
        {
            box[n - 1].r++; box[n - 1].t = min(box[n - 1].t, t); box[n - 1].b = max(box[n - 1].b, b);
        }
        else
        {
            box[n].l = x; box[n].r = x + 1; box[n].t = t; box[n].b = b; n++;
        }
    }
    if (n != sizeof(words) - 1)
        return;
    for (int i = 0; i < n; i++)
        if (words[i] == 'I') { box[i].l--; box[i].r++; } /* its serifs are very faint */

    float match = 0;
    for (int pass = 0; pass < 2; pass++)
    {
        for (int i = 0; i < n; i++)
        {
            const GLYPH* g = &g_high[0].g[(BYTE)words[i]];
            int l = CELL, t = CELL, r = 0, b = 0;
            for (int y = 0; g->px && y < g->h; y++)
                for (int x = 0; x < g->w; x++)
                    if (g->px[y * CELL + x] * 10 > g_high[0].max * 3) { l = min(l, x); t = min(t, y); r = max(r, x + 1); b = max(b, y + 1); }
            if (r <= l)
                return;

            int k = pass + 1, w = min(box[i].r - box[i].l, words[i] == ':' ? 2 : 99) * k, h = (box[i].b - box[i].t) * k;
            float ab = 0, aa = 0.001f, bb = 0.001f;
            for (int y = 0; y < h; y++)
            {
                for (int x = 0; x < w; x++)
                {
                    float v = 0;
                    for (int j = 0; j < 16; j++) /* mean of the covered part of the letter */
                        v += g->px[(int)(t + (y + (j / 4 + 0.5f) / 4) * (b - t) / h) * CELL + (int)(l + (x + (j % 4 + 0.5f) / 4) * (r - l) / w)];
                    v = min(v * 1.25f / 16 / g_high[0].max, 1.0f);
                    if (!pass)
                    {
                        float q = g_ink[(box[i].t + y) * LABEL_W + box[i].l + x] / 255.0f;
                        ab += v * q; aa += v * v; bb += q * q;
                        continue;
                    }
                    int right = box[i].l >= LABEL_W / 2, ax = 2 + (box[i].l - (right ? 416 : 4)) * 2 + x, ay = box[i].t * 2 + y;
                    const int* c = row[ay / 2];
                    g_atlas[(LABEL_Y + 2 + right * (LABEL_H * 2 + 2) + ay) * ATLAS_W + ax] = (DWORD)(255 * v) << 24 | c[2] << 16 | c[1] << 8 | c[0];
                }
            }
            match += ab / sqrtf(aa * bb) / n;
        }
        if (!pass && match < 0.8f)
            return;
    }

    for (int y = 0; y < LABEL_H; y++)
    {
        for (int x = 0; x < LABEL_W; x++)
        {
            int from = x;
            for (int i = 0; i < 100 && g_ink[y * LABEL_W + from] > 12; i++)
                from = (from + 37) % LABEL_W;
            g_bar_clean[y * LABEL_W + x] = g_bar[y * LABEL_W + from];
        }
    }

    g_label_state = 1;
    g_atlas_new = TRUE;
}

static void show_labels(void)
{
    int x0 = (g_w - LABEL_W) / 2, ink = 0, same = 0;

    if (g_scale <= 120 || !g_text_gl || !g_text_ready || x0 < 0)
        return;
    if (!g_label_state)
        read_labels();
    if (g_label_state != 1 || g_nletters + 2 > MAX_LETTERS)
        return;

    for (int i = 0; i < LABEL_H * LABEL_W; i++)
    {
        if (g_ink[i] < 128) continue;
        ink++;
        same += g_frame[i / LABEL_W * g_w + x0 + i % LABEL_W] == g_bar[i];
    }
    if (same * 100 < ink * 97)
        return;

    for (int i = 0; i < LABEL_H * LABEL_W; i++)
        if (g_ink[i] > 12)
            g_show[i / LABEL_W * g_w + x0 + i % LABEL_W] = g_bar_clean[i];

    for (int i = 0; i < 2; i++)
    {
        LETTER* l = &g_letters[g_nletters++];
        memset(l, 0, sizeof(*l));
        l->x = x0 + (i ? 416 : 4); l->w = 380; l->h = LABEL_H; l->pair = LABELS; l->ch = i;
    }
}

/* Finds the letters that are still visible and takes them out of g_show */
/* Frames throw a faint shadow over finished text: the pixel is still that of the letter, only a little darker */
static BOOL still_there(int now, int after, int before)
{
    if (now == after)
        return TRUE;
    if (now == before || now == KEY || after == KEY)
        return FALSE;

    const BYTE* n = (const BYTE*)(0x694550 + now * 4), *a = (const BYTE*)(0x694550 + after * 4), *b = (const BYTE*)(0x694550 + before * 4);
    int da = 0, db = 0;
    for (int k = 0; k < 3; k++)
    {
        if (abs(n[k] - a[k]) > 40)
            return FALSE;
        da += abs(n[k] - a[k]);
        db += abs(n[k] - b[k]);
    }
    return before == KEY || da <= db;
}

static void collect_text(BOOL modal)
{
    memcpy(g_show, g_frame, g_w * g_h);
    g_nletters = 0;

    for (int i = g_nrec - 1; i >= 0; i--)
    {
        STRREC* r = &g_rec[i];
        const FONT* f = &g_low[g_pairs[r->pair].low];
        int n = r->r - r->l, cx = r->x, seen = 0;
        const BYTE* before = g_arena + r->off, *after = before + n * (r->b - r->t);

        int color = r->color;
        for (int d = 1; color < 0 && d < 40; d++) /* a single thin letter: ask its neighbours */
        {
            const STRREC* q = i - d >= 0 && g_rec[i - d].len && g_rec[i - d].gp == r->gp && g_rec[i - d].color >= 0 ? &g_rec[i - d] :
                i + d < g_nrec && g_rec[i + d].gp == r->gp && g_rec[i + d].color >= 0 ? &g_rec[i + d] : NULL;
            if (q && abs(q->y - r->y) < 60)
                color = q->color;
        }
        if (color < 0)
            color = r->faint;

        /* first look at all letters, then take them out: neighbours can overlap */
        BYTE visible[124] = { 0 };
        for (int pass = 0; pass < 2; pass++)
        {
            cx = r->x;
            for (int k = 0; k < r->len; k++)
            {
                int c = (BYTE)r->text[k], one = 1, x0 = cx - letter_offset(r->gp, c);
                const GLYPH* g = &f->g[c];
                cx += char_width(r->gp, &r->text[k], &one);
                if (!g->px || !g_high[g_pairs[r->pair].high].g[c].px || (pass && !visible[k]))
                    continue;

                int changed = 0, same = 0, exact = 0, strong = 0, drawn = 0;
                for (int y = 0; y < g->h; y++)
                {
                    for (int x = 0; x < g->w; x++)
                    {
                        int v = g->px[y * CELL + x], sx = x0 + x, sy = r->y + y;
                        if (!v)
                            continue;
                        strong += v * 10 >= f->max * 7;
                        if (sx < r->l || sx >= r->r || sy < r->t || sy >= r->b)
                            continue; /* cut off */
                        int p = (sy - r->t) * n + sx - r->l;
                        BYTE* now = g_show + sy * g_w + sx;
                        if (after[p] == before[p])
                            continue;
                        if (pass)
                        {
                            if (still_there(*now, after[p], before[p]))
                                *now = before[p];
                            continue;
                        }
                        changed++;
                        same += still_there(*now, after[p], before[p]);
                        exact += *now == after[p];
                        drawn += v * 10 >= f->max * 7;
                    }
                }

                if (!pass)
                    visible[k] = changed && exact * 2 >= changed && same * 100 >= changed * 90 && drawn * 10 >= strong * 9;
                else if (g_nletters < MAX_LETTERS)
                {
                    LETTER* l = &g_letters[g_nletters++];
                    l->x = x0; l->y = r->y; l->w = g->adv; l->h = g->h; l->pair = r->pair; l->ch = c; l->color = color; l->label = r->label;
                    seen++;
                }
            }
        }

        if (!seen)
            r->len = 0;
    }

    if (g_keyed)
        show_labels();

    /* while a window is open the text is not drawn anew, forget only what has disappeared */
    if (modal)
    {
        int out = 0, used = 0;
        for (int i = 0; i < g_nrec; i++)
        {
            if (!g_rec[i].len)
                continue;
            STRREC r = g_rec[i];
            int size = (r.r - r.l) * (r.b - r.t) * 2;
            memmove(g_arena + used, g_arena + r.off, size);
            r.off = used;
            used += size;
            g_rec[out++] = r;
        }
        g_nrec = out;
        g_arena_used = used;
    }
}

static BOOL hook_text()
{
    static const BYTE code[] = { 0x55, 0x8B, 0xEC, 0x83, 0xEC, 0x18 };
    BYTE* p = (BYTE*)0x4772E5;
    DWORD old;
    BYTE* t = VirtualAlloc(NULL, 16, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE);

    if (!t || memcmp(p, code, 6) || !VirtualProtect(p, 6, PAGE_EXECUTE_READWRITE, &old))
        return FALSE;
    memcpy(t, code, 6);
    t[6] = 0xE9;
    *(DWORD*)(t + 7) = (DWORD)(p + 6) - (DWORD)(t + 11);
    org_string = (STRPROC)t;
    p[0] = 0xE9;
    *(DWORD*)(p + 1) = (DWORD)my_string - (DWORD)(p + 5);
    p[5] = 0x90;
    VirtualProtect(p, 6, old, &old);
    FlushInstructionCache(GetCurrentProcess(), p, 6);
    return TRUE;
}

/* A new picture of the map starts */
static void __thiscall my_ground(void* self)
{
    restore_tables();
    g_keyed = FALSE;
    org_ground(self);
}

/* The finished picture was shown. Windows are drawn over the last picture, so they need the plain background again. */
static unsigned primary_sum()
{
    unsigned sum = 0;
    if (g_ddraw.primary && g_ddraw.primary->surface && g_ddraw.primary->pitch >= g_w && g_ddraw.primary->height >= g_h)
        for (int y = 0; y < g_h; y++)
        {
            const unsigned* p = (const unsigned*)((const BYTE*)g_ddraw.primary->surface + y * g_ddraw.primary->pitch);
            for (int x = 0; x < g_w / 4; x++)
                sum = (sum << 1 | sum >> 31) + p[x];
        }
    return sum;
}

static void after_show()
{
    double t0 = perf_now();
    EnterCriticalSection(&g_cs);
    if (g_menu)
        g_menu_sum = primary_sum();
    if (g_keyed && screen_ok() && g_w == g_ddraw.width && g_h == g_ddraw.height)
        paste_screen(g_frame);
    LeaveCriticalSection(&g_cs);
    perf_add(P_SHOW, t0);
}

static void __cdecl my_show_cursor(void) { org_show_cursor(); after_show(); }
/* The game redraws the cursor on its own when the mouse moves. It would stay on the plain background,
   and it is not needed: the visible cursor is drawn separately. */
static void __cdecl my_move_cursor(void)
{
    /* also not while the map is being drawn: the cursor would become a part of it */
    if (!g_keyed && !g_published)
        org_move_cursor();
}

static void __cdecl my_flip(void) { org_flip(); after_show(); }

/* The map is complete, the interface is drawn from here on */
/* The picture of the map. While a mission is being loaded the game can come here without drawing the map,
   then the plain background is still on the screen and must not be taken for it. */
static void take_world()
{
    BYTE* src = (BYTE*)GI(SCREEN_PTR);
    int pitch = GI(SCREEN_PITCH), key = 0, all = 0;

    for (int y = 3; y < g_h; y += 8)
        for (int x = 3; x < g_w; x += 8, all++)
            key += src[y * pitch + x] == KEY;

    if (key * 100 < all)
    {
        copy_screen(g_world);
        return;
    }

    BOOL old = g_published && GetTickCount() - g_frame_tick < 1000;
    for (int y = 0; y < g_h; y++)
        for (int x = 0; x < g_w; x++)
        {
            BYTE c = src[y * pitch + x], *d = g_world + y * g_w + x;
            if (c != KEY) *d = c;
            else if (!old) *d = 0;
        }
}

/* The game draws the window for messages a moment before the rest of the interface, on the map. It has to wait. */
static BOOL g_chat_due;
static void __cdecl my_chat(void) { g_chat_due = TRUE; }

static void __cdecl my_hints(void)
{
    g_game_tick = GetTickCount();
    if (g_auto)
        g_scale = auto_scale();

    /* the game draws the messages and counts their time down right after it, so the last picture has no time left */
    g_hint = GI(HINT_TIME) != 0;
    g_hint_rows = 0;
    for (int i = 0; i < 4; i++)
        if (GI(HINT_TIMES + 4 * i)) g_hint_rows = i + 1;
    if (GI(HINT_EXTRA)) g_hint_rows = 5; /* one more line above them */

    org_orders(); /* order markers belong to the map */

    EnterCriticalSection(&g_cs);

    if (screen_ok() && !GB(NO_TEXT) && GB(REPLAY_MODE) != 1)
    {
        g_have_world = need_buffers();
        if (g_have_world)
        {
            double t0 = perf_now();
            take_world();
            change_tables();
            for (int y = 0; y < g_h; y++)
                memset((BYTE*)GI(SCREEN_PTR) + y * GI(SCREEN_PITCH), KEY, g_w);
            g_keyed = TRUE;
            g_menu = FALSE;
            g_nrec = g_arena_used = 0;
            perf_add(P_MAP, t0);
        }

        g_world_new = TRUE;
    }
    else
    {
        g_have_world = FALSE;
    }

    SetRectEmpty(&g_panel_cur);
    SetRectEmpty(&g_chat);
    LeaveCriticalSection(&g_cs);

    if (g_chat_due)
        ((VOIDPROC)0x4BC3ED)();
    g_chat_due = FALSE;

    org_hints();
}

static void __cdecl my_orders(void) {}

static void add_panel(int x0, int y0, int x1, int y1)
{
    RECT rc = { x0, y0, x1, y1 };
    UnionRect(&g_panel_cur, &g_panel_cur, &rc);
}

static void __cdecl my_std_rect(int a, int b, int c, int d) { add_panel(a, b, c, d); org_std_rect(a, b, c, d); }
static void __cdecl my_left_rect(int a, int b, int c, int d) { add_panel(a, b, c, d); org_left_rect(a, b, c, d); }
static void __cdecl my_right_rect(int a, int b, int c, int d) { add_panel(a, b, c, d); org_right_rect(a, b, c, d); }

/* The window where messages to other players are typed. The game goes on meanwhile. */
static void note_chat(int x0, int y0, int x1, int y1)
{
    SetRect(&g_chat, x0 - 18, y0 - 18, x1 + 18, y1 + 18);
    g_chat_tick = GetTickCount();
}

static void __cdecl my_chat_bar(int a, int b, int c, int d)
{
    note_chat(a, b, c, d);
    ((FRAMEPROC)0x474096)(a, b, c, d);
}

static void __cdecl my_chat_table(int a, int b, int c, int d, int m)
{
    note_chat(a, b, c, d);
    ((void(__cdecl*)(int, int, int, int, int))0x474281)(a, b, c, d, m);
}

/* Bounding box of the interface inside l,t,r,b */
static BOOL find_ui(int l, int t, int r, int b, const RECT* skip, int nskip, RECT* out)
{
    l = max(l, 0); t = max(t, 0); r = min(r, g_w); b = min(b, g_h);
    SetRect(out, r, b, l, t);

    if (l >= r || t >= b)
        return FALSE;

    for (int y = t; y < b; y++)
    {
        const BYTE* f = g_frame + y * g_w;

        for (int x = l; x < r; x++)
        {
            if (f[x] == KEY)
            {
                x = skip_key(y, x, r);
                if (x >= r)
                    break;
            }

            BOOL ignore = FALSE;
            for (int i = 0; i < nskip; i++)
            {
                if (x >= skip[i].left && x < skip[i].right && y >= skip[i].top && y < skip[i].bottom)
                {
                    x = skip[i].right - 1;
                    ignore = TRUE;
                    break;
                }
            }
            if (ignore)
                continue;

            if (x < out->left) out->left = x;
            if (x >= out->right) out->right = x + 1;
            if (y < out->top) out->top = y;
            if (y >= out->bottom) out->bottom = y + 1;
        }
    }

    return out->right > out->left && out->bottom > out->top;
}

/* Drops outer rows and columns that contain only a few stray pixels */
static BOOL trim(RECT* rc, const RECT* skip, int nskip)
{
    static int cols[8192];
    int l = rc->left, t = rc->top, r = min(rc->right, 8192), b = rc->bottom, top = b, bottom = t;

    memset(cols, 0, sizeof(cols));

    for (int y = t; y < b; y++)
    {
        int row = 0;
        for (int x = l; x < r; x++)
        {
            if (g_frame[y * g_w + x] == KEY)
            {
                x = skip_key(y, x, r) - 1;
                continue;
            }
            BOOL ignore = FALSE;
            for (int i = 0; i < nskip && !ignore; i++)
                ignore = x >= skip[i].left && x < skip[i].right && y >= skip[i].top && y < skip[i].bottom;
            if (!ignore)
            {
                row++;
                cols[x]++;
            }
        }
        if (row >= 12)
        {
            top = min(top, y);
            bottom = y + 1;
        }
    }

    while (l < r && cols[l] < 8) l++;
    while (r > l && cols[r - 1] < 8) r--;
    SetRect(rc, l, top, r, bottom);
    return r > l && bottom > top;
}

static OVERLAY* add(OVERLAY* o, int* n, const RECT* src, float ax, float ay, float dx, float dy, float k)
{
    static OVERLAY dummy;
    OVERLAY* v = *n < MAX_OVERLAYS ? &o[(*n)++] : &dummy;
    memset(v, 0, sizeof(*v));
    v->src = *src;
    v->ax = ax; v->ay = ay; v->dx = dx; v->dy = dy;
    v->k = max(k, 1.0f);
    return v;
}

/* The menu that hangs on the resource bar. Found by its picture, the game's own flag is not reliable. */
static BOOL find_menu(RECT* rc)
{
#define UI(x, y) (g_frame[(y) * g_w + (x)] != KEY)
    int x = g_w / 2 - 50, x2 = g_w / 2 + 50, l = x, r = x2, b = 24;

    while (b < g_h && UI(x, b) && UI(x2, b)) b++;
    if (b < 60 || b > g_h * 2 / 3)
        return FALSE;

    while (l > 0 && UI(l - 1, 45)) l--;
    while (r < g_w && UI(r, 45)) r++;
    if (r - l > 700)
        return FALSE;

    SetRect(rc, l - 14, BAR, r + 14, b + 14);
    return TRUE;
}

/* Later entries are drawn on top */
static int layout(OVERLAY* o, BOOL modal)
{
    int n = 0, nskip = 0;
    float w = (float)g_w, h = (float)g_h, cx = g_w / 2.0f;
    float k = g_scale / 100.0f;
    float nw = notch_w(), nh = notch_h();
    RECT rc, skip[8];

    /* minimap */
    int mx = GI(MINI_X), my = GI(MINI_Y);
    float right_used = 0;
    if (mx > g_w / 2 && my > g_h / 4 && mx < g_w && my < g_h && find_ui(mx - 24, my - 34, g_w, g_h, NULL, 0, &rc))
    {
        rc.left = min(rc.left, mx - 12); rc.top = min(rc.top, my - 12);
        rc.right = g_w; rc.bottom = g_h;
        float mk = min(k, min(w * 0.45f / (rc.right - rc.left), h * 0.6f / (rc.bottom - rc.top)));
        OVERLAY* v = add(o, &n, &rc, w, h, 0, 0, mk);
        right_used = (rc.right - rc.left) * v->k;
        skip[nskip++] = rc;
    }

    /* selected units and orders */
    RECT p = g_panel;
    BOOL has_panel = !IsRectEmpty(&p) && p.left >= 0 && p.left < 200 && p.top > g_h / 2 && p.bottom <= g_h;
    int ptop = has_panel ? p.top - 34 : g_h;
    int pright = has_panel ? p.right + 16 : 640;
    float pk = min(k, min((w - right_used - 8) / pright, h * 0.45f / 172.0f));

    if (has_panel && find_ui(0, ptop, pright, g_h, NULL, 0, &rc))
    {
        rc.left = 0; rc.bottom = g_h;
        add(o, &n, &rc, 0, h, 0, 0, pk);
        skip[nskip++] = rc;
    }

    /* tooltips and messages */
    int hy = GI(HINT_Y), rows = g_hint_rows;
    if (hy > g_h / 2 && hy < g_h && (rows || g_hint) &&
        find_ui(0, hy - 20 * rows - 4, (int)((w - right_used - 8) / max(pk, 1.0f)), min(ptop, hy + 44), NULL, 0, &rc))
    {
        rc.left = 0;
        add(o, &n, &rc, 0, h, 0, 0, pk);
        skip[nskip++] = rc;
    }

    /* icons, top left */
    float tk = min(k, (cx - nw / 2) / 404.0f);
    if (find_ui(0, BAR, 232, min(344, ptop), NULL, 0, &rc))
    {
        add(o, &n, &rc, 0, 0, 0, 0, tk);
        skip[nskip++] = rc;
    }

    /* unit information, right */
    int right_limit = right_used ? my - 35 : g_h;
    if (find_ui(g_w - 320, BAR, g_w, min(640, right_limit), skip, nskip, &rc))
    {
        float room = h - (right_used ? (h - my + 34) * k : 0);
        add(o, &n, &rc, w, 0, 0, 0, min(tk, max(room, 1.0f) / rc.bottom));
        skip[nskip++] = rc;
    }

    /* resources: one half on each side of the camera, the arrow below it */
    float gap = max(nw / 2 - 15 * tk, 0);
    int reach = (int)((cx - gap) / max(tk, 1.0f)) + 1;
    RECT menu;
    BOOL has_menu = find_menu(&menu);
    int bar = has_menu ? BAR_SOLID : BAR;
    if (has_menu)
    {
        /* the menu covers a part of the bar's shadow, the same piece is taken from the side of it */
        int x0 = max((int)cx - reach, 0), x1 = min((int)cx + reach, g_w), in = (int)cx - 15 - menu.left;
        if (menu.left - in > x0 && menu.right + in < x1)
        {
            SetRect(&rc, x0, BAR_SOLID, menu.left, BAR);
            add(o, &n, &rc, cx, 0, -gap, 0, tk);
            SetRect(&rc, menu.left - in, BAR_SOLID, menu.left, BAR);
            add(o, &n, &rc, cx, 0, -gap + in * tk, 0, tk);
            in = menu.right - (int)cx - 15;
            SetRect(&rc, menu.right, BAR_SOLID, x1, BAR);
            add(o, &n, &rc, cx, 0, gap, 0, tk);
            SetRect(&rc, menu.right, BAR_SOLID, menu.right + in, BAR);
            add(o, &n, &rc, cx, 0, gap - in * tk, 0, tk);
        }
    }
    if (nw > 0)
    {
        /* ornament behind the camera, closes the gaps next to it */
        int fill = (int)(nw / max(tk, 1.0f)) + 8;
        int gapw = (int)(nw / max(tk, 1.0f) + 0.5f);
        SetRect(&rc, 2, BAR_SOLID, 2 + gapw, BAR);
        add(o, &n, &rc, 2 + gapw / 2.0f, 0, cx - 2 - gapw / 2.0f, 0, tk);
        SetRect(&rc, 2, 0, 2 + fill, BAR_SOLID);
        add(o, &n, &rc, 2 + fill / 2.0f, 0, cx - 2 - fill / 2.0f, 0, tk);
    }
    SetRect(&rc, max((int)cx - reach, 0), 0, (int)cx - 15, bar);
    add(o, &n, &rc, cx, 0, -gap, 0, tk);
    SetRect(&rc, (int)cx + 15, 0, min((int)cx + reach, g_w), bar);
    add(o, &n, &rc, cx, 0, gap, 0, tk);
    SetRect(&rc, (int)cx - 15, 0, (int)cx + 15, 24);
    add(o, &n, &rc, cx, 0, 0, arrow_y(), tk);
    SetRect(&skip[nskip++], 0, 0, g_w, BAR);

    if (has_menu)
    {
        add(o, &n, &menu, cx, 0, 0, arrow_y(), min(tk, (h - nh) / menu.bottom));
        skip[nskip++] = menu;
    }

    if (!modal && !IsRectEmpty(&g_chat) && find_ui(g_chat.left, g_chat.top, g_chat.right, g_chat.bottom, skip, nskip, &rc))
    {
        float cy = h / 2, dk = k;
        dk = min(dk, cx / max(max(cx - rc.left, rc.right - cx), 1.0f));
        dk = min(dk, (cy - nh) / max(cy - rc.top, 1.0f));
        add(o, &n, &rc, cx, cy, 0, 0, dk);
        skip[nskip++] = rc;
    }

    /* windows in the middle: menus, saving, loading, options */
    if (modal && find_ui((int)cx - 600, 40, (int)cx + 600, g_h - 24, skip, nskip, &rc) && trim(&rc, skip, nskip))
    {
        if (rc.right - rc.left > 1180 && rc.bottom - rc.top > g_h - 90)
            return 0; /* a full screen page */

        if (rc.right - rc.left < 100 || rc.bottom - rc.top < 50)
            return n; /* too small for a window */

        float cy = h / 2;
        float dk = k;
        dk = min(dk, cx / max(max(cx - rc.left, rc.right - cx), 1.0f));
        dk = min(dk, (cy - nh) / max(cy - rc.top, 1.0f));
        dk = min(dk, cy / max(rc.bottom - cy, 1.0f));
        add(o, &n, &rc, cx, cy, 0, 0, dk);
    }

    return n;
}

/* The main menu and its pages. The game draws them in a small resolution and only the parts that change. */
static void menu_picture()
{
    const BYTE* clean = (const BYTE*)0x71D538;
    BYTE* with = (BYTE*)0x71D938;

    org_cursor(); /* takes the old cursor out of the picture, keeps what is under the new one */

    int cx = GI(0x71CD28), cy = GI(0x71CD2C), pitch = GI(SCREEN_PITCH);
    BYTE* scr = (BYTE*)GI(SCREEN_PTR);

    memset(g_cursor, KEY, sizeof(g_cursor));
    for (int y = max(-cy, 0); y < 32 && cy + y < g_h; y++)
    {
        for (int x = max(-cx, 0); x < 32 && cx + x < g_w; x++)
        {
            BYTE c = with[y * 32 + x], b = clean[y * 32 + x];
            int px = cx + x - GI(MOUSE_X) + CUR, py = cy + y - GI(MOUSE_Y) + CUR;
            if (c == b)
                continue;
            if (px >= 0 && py >= 0 && px < CUR * 2 && py < CUR * 2)
                g_cursor[py * CUR * 2 + px] = c == KEY ? 0 : c;
            if (scr[(cy + y) * pitch + cx + x] == c)
                scr[(cy + y) * pitch + cx + x] = b;
        }
    }
    memcpy(with, clean, 32 * 32);

    static LETTER old[sizeof(g_letters) / sizeof(g_letters[0])];
    static BYTE cursor[sizeof(g_cursor)];
    static int nold;
    BOOL fresh = !(g_menu && g_published);

    copy_screen(g_frame);
    collect_text(TRUE);
    if (fresh || nold != g_nletters || memcmp(old, g_letters, nold * sizeof(LETTER)) != 0 ||
        memcmp(cursor, g_cursor, sizeof(cursor)) != 0 || memcmp(g_base, g_show, g_w * g_h) != 0)
    {
        nold = g_nletters;
        memcpy(old, g_letters, nold * sizeof(LETTER));
        memcpy(cursor, g_cursor, sizeof(cursor));
        memcpy(g_base, g_show, g_w * g_h);
        g_seq++;
    }

    g_n = 0;
    g_modal = FALSE;
    g_zoom = g_zoom_to = 1.0f;
    g_vx = g_vy = 0;
    g_menu = g_published = TRUE;
    g_frame_tick = GetTickCount();
}

/* The interface is complete, only the cursor is missing */
static void __cdecl my_cursor(void)
{
    BOOL done = FALSE;
    double t0 = perf_now(), t = t0;
#define STAGE(what) perf_add(what, t), t = perf_now()

    EnterCriticalSection(&g_cs);
    STAGE(P_WAIT);
    refresh_mouse();

    if (menu_ok() && g_text_gl && g_menu_gl && need_buffers())
    {
        menu_picture();
        LeaveCriticalSection(&g_cs);

        /* the game would draw the menu as often as it can and keep a whole processor core busy */
        static LARGE_INTEGER last, freq;
        LARGE_INTEGER now;
        if (!freq.QuadPart)
            QueryPerformanceFrequency(&freq);
        QueryPerformanceCounter(&now);
        int ms = (int)((now.QuadPart - last.QuadPart) * 1000 / freq.QuadPart);
        if (ms >= 0 && ms < 15)
            Sleep(15 - ms);
        QueryPerformanceCounter(&last);
        return;
    }
    g_menu = FALSE;

    if (!screen_ok() || g_w != g_ddraw.width || g_h != g_ddraw.height)
    {
        g_keyed = FALSE;
        restore_tables();
    }

    if (g_have_world && g_keyed)
    {
        copy_screen(g_frame);
        find_used();
        STAGE(P_FIND);
        compose();
        STAGE(P_COMPOSE);
        collect_text(!g_world_new);
        STAGE(P_TEXT);
        g_panel = g_panel_cur;

        g_n = layout(g_ov, !g_world_new);
        STAGE(P_LAYOUT);
        g_modal = !g_world_new;
        if (g_modal)
            g_modal_tick = GetTickCount();

        g_world_new = FALSE;
        g_published = TRUE;

        memcpy(g_base, g_full, g_w * g_h);
        if (g_n > 0)
            memcpy(g_base, g_world, g_w * BAR);

        for (int i = 0; i < g_n; i++)
            for (int y = g_ov[i].src.top; y < g_ov[i].src.bottom; y++)
                memcpy(g_base + y * g_w + g_ov[i].src.left, g_world + y * g_w + g_ov[i].src.left, g_ov[i].src.right - g_ov[i].src.left);

        g_frame_tick = GetTickCount();
        done = TRUE;
    }
    else
    {
        g_published = FALSE;
    }

    if (done)
    {
        /* the cursor alone on the plain background */
        BYTE* scr = (BYTE*)GI(SCREEN_PTR);
        int pitch = GI(SCREEN_PITCH), x0 = GI(MOUSE_X) - CUR, y0 = GI(MOUSE_Y) - CUR;
        int l = max(x0, 0), r = min(x0 + CUR * 2, g_w);

        for (int y = max(y0, 0); y < min(y0 + CUR * 2, g_h) && r > l; y++)
            memset(scr + y * pitch + l, KEY, r - l);

        org_cursor();

        memset(g_cursor, KEY, sizeof(g_cursor));
        /* nothing but the picture of the cursor itself, 32x32 */
        int top = max(max(y0, GI(0x71CD2C)), 0), b = min(min(y0 + CUR * 2, GI(0x71CD2C) + 32), g_h);
        l = max(l, GI(0x71CD28)); r = min(r, GI(0x71CD28) + 32);
        for (int y = top; y < b && r > l; y++)
            memcpy(g_cursor + (y - y0) * CUR * 2 + l - x0, scr + y * pitch + l, r - l);

        /* the ordinary picture for screenshots and as a fallback */
        paste_screen(g_full);
        g_seq++;
    }

    org_cursor();
    LeaveCriticalSection(&g_cs);
    if (done)
        STAGE(P_BASE);
    perf_add(P_UI, t0);
}

static BOOL g_escape_repeat;

/* A key that is held down sends its message again and again */
void uis_key_down(WPARAM key, LPARAM info)
{
    if (key == VK_ESCAPE)
        g_escape_repeat = (info & 0x40000000) != 0;
}

/* Escape: cancels like before, and opens or closes the menu if there was nothing to cancel */
static void __cdecl my_escape(void)
{
    static const DWORD modes[] = { 0x1021CC0, 0x276C63C, 0x8FBB1C, 0x276C2AA, 0x276E7F1, 0x10261A8, 0x10261A9, 0x276C2AB, 0x2748DE1 };
    static DWORD last;
    DWORD now = GetTickCount();
    BOOL busy = g_escape_repeat || now - last < 200
        || now - g_modal_tick < 400     /* it has just closed a window */
        || now - g_chat_tick < 400 || GB(0x8FBB55)
        || GI(0x1110538) || GI(0x1110530) == 1;

    for (int i = 0; i < sizeof(modes) / sizeof(modes[0]); i++)
        busy = busy || GB(modes[i]);

    last = now;
    org_escape();

    if (!busy && g_keyed)
    {
        GB(MENU_OPEN) = !GB(MENU_OPEN);
        GB(0x10261B4) = 1; /* build the menu anew */
    }
}

/* The frame on the minimap shows the part of the map that is really visible */
/* The frame drawn with the mouse to select units belongs to the map. Units are selected while it grows,
   so the panels have to be found at the same time and must not be mixed up with it. */
static void __cdecl my_select_frame(int x, int y, int w, int h, int color)
{
    BOOL done = FALSE;

    EnterCriticalSection(&g_cs);
    if (g_keyed && g_have_world && screen_ok() && g_w == g_ddraw.width && g_h == g_ddraw.height)
    {
        int l = min(x, x + w - 1), r = max(x, x + w - 1), t = min(y, y + h - 1), b = max(y, y + h - 1);

        for (int i = max(l, 0); i <= min(r, g_w - 1); i++)
        {
            if (t >= 0 && t < g_h) g_world[t * g_w + i] = (BYTE)color;
            if (b >= 0 && b < g_h) g_world[b * g_w + i] = (BYTE)color;
        }
        for (int i = max(t, 0); i <= min(b, g_h - 1); i++)
        {
            if (l >= 0 && l < g_w) g_world[i * g_w + l] = (BYTE)color;
            if (r >= 0 && r < g_w) g_world[i * g_w + r] = (BYTE)color;
        }
        done = TRUE;
    }
    LeaveCriticalSection(&g_cs);

    if (!done)
        org_rect(x, y, w, h, color);
}

static void __cdecl my_view_frame(int x, int y, int w, int h, int color)
{
    EnterCriticalSection(&g_cs);
    if (active() && zoomed())
    {
        int x1 = (int)(x + (g_vx + g_w / g_zoom) * w / g_w + 0.5f), y1 = (int)(y + (g_vy + g_h / g_zoom) * h / g_h + 0.5f);
        x = (int)(x + g_vx * w / g_w + 0.5f);
        y = (int)(y + g_vy * h / g_h + 0.5f);
        w = max(x1 - x, 4);
        h = max(y1 - y, 4);
    }
    LeaveCriticalSection(&g_cs);
    org_rect(x, y, w, h, color);
}

/* ---- "Interface Scale" in the options, below the resolution ---- */
static const int g_steps[] = { 0, 100, 125, 150, 175, 200 };
#define STEPS (sizeof(g_steps) / sizeof(g_steps[0]))
#define CUR_LINE(box) (*(int*)((BYTE*)(box) + 0xB9))
#define CHOSEN GI(0x716CF0)

static int auto_scale()
{
    int w = g_ddraw.width;
    return w < 1280 ? g_scale : min(max((w * 100 / 1440 + 12) / 25 * 25, 100), 300);
}

static void set_scale(int k, BOOL save)
{
    g_auto = k == 0;
    InterlockedExchange(&g_scale, g_auto ? auto_scale() : k);

    if (save)
    {
        char buf[16];
        _snprintf(buf, sizeof(buf), "%d", k);
        WritePrivateProfileStringA("DMCR", "ui_scale", buf, g_config.ini_path);
    }
}

typedef void*(__thiscall* ADDBOX)(void*, void*, int, int, int, int, int, int, void*, void*, void*);
static void* g_box;
static BOOL g_box_touched;
static int g_box_line, g_box_old;   /* line applied already, value to go back to */
static BYTE g_box_shown[50][140];

/* The list of resolutions moves up a little, the new list goes under it */
static void* __thiscall my_add_box(void* self, void* parent, int x, int y, int gp, int a, int b, int c, void* f1, void* f2, void* e)
{
    static const ADDBOX add_box = (ADDBOX)0x46EBD2;
    static void(__thiscall* const add_line)(void*, const char*) = (void*)0x46F21C;
    void* modes = add_box(self, parent, x, y - 10, gp, a, b, c, f1, f2, e);

    g_box_old = g_auto ? 0 : g_scale;
    g_box_line = 0;
    g_box_touched = FALSE;
    if ((g_box = add_box(self, parent, x, y + 12, gp, a, b, c, f1, f2, e)))
    {
        for (int i = 0; i < STEPS; i++)
        {
            char text[16] = "Auto";
            if (g_steps[i])
            {
                _snprintf(text, sizeof(text), "%d%%", g_steps[i]);
                if (g_box_old >= g_steps[i])
                    g_box_line = i;
            }
            add_line(g_box, text);
        }
        CUR_LINE(g_box) = g_box_line;

        /* the main menu explains things in its lower left corner, a slash starts a new line */
        if (GI(REAL_LX) < 1280)
            *(const char**)((BYTE*)g_box + 0x1B) = "Size of the panels, menus and text during the game."
                "/You can also change it while playing: press Fn+F10 (just F10 on some keyboards).";
    }
    memset(g_box_shown, 0, sizeof(g_box_shown));
    return modes;
}

/* The names of the settings are a part of the picture: "Video Resolution" follows its list, the new name is written */
static void box_names(int dx, int dy)
{
    const BYTE* pal = (const BYTE*)0x694550;
    BYTE* scr = (BYTE*)GI(SCREEN_PTR), pic[50][140], out[50][140];
    int pitch = GI(SCREEN_PITCH), x0 = 97 + dx, y0 = 198 + dy;

    if (x0 < 0 || y0 < 0 || x0 + 140 > GI(REAL_LX) || y0 + 50 > GI(REAL_LY))
        return;

    for (int y = 0; y < 50; y++)
        memcpy(pic[y], scr + (y0 + y) * pitch + x0, 140);
    if (memcmp(pic, g_box_shown, sizeof(pic)) == 0)
        return; /* nothing was drawn anew */

#define BRIGHT(c) (pal[(c) * 4] * 3 + pal[(c) * 4 + 1] * 6 + pal[(c) * 4 + 2] > 480)
    memcpy(out, pic, sizeof(out));
    for (int y = 15; y < 32; y++)       /* the old place becomes plain */
        for (int x = 0; x < 140; x++)
        {
            BOOL near_text = FALSE;
            for (int j = -1; j <= 1 && !near_text; j++)
                for (int i = max(x - 1, 0); i <= min(x + 1, 139); i++)
                    near_text |= BRIGHT(pic[y + j][i]);
            if (near_text)
                out[y][x] = pic[y < 23 ? y - 9 : y - 17][x];
        }
    for (int y = 15; y < 32; y++)
        for (int x = 0; x < 140; x++)
            if (BRIGHT(pic[y][x]) && x > 0)
                out[y - 10][x - 1] = pic[y][x]; /* one to the left, so it is in line with the name below */
#undef BRIGHT

    for (int y = 0; y < 50; y++)
        memcpy(scr + (y0 + y) * pitch + x0, out[y], 140);

    /* the colour of the brightest tenth of the old name */
    int lights = 0, count[1024] = { 0 }, best = 1023;
    float sum[4] = { 0 };
#define LIGHT(c) ((pal[(c) * 4] * 3 + pal[(c) * 4 + 1] * 6 + pal[(c) * 4 + 2]) * 1023 / 2550)
    for (int y = 15; y < 32; y++)
        for (int x = 0; x < 140; x++)
            if (LIGHT(pic[y][x]) * 2550 / 1023 > 480)
                lights++, count[LIGHT(pic[y][x])]++;
    for (int seen = 0; best > 0 && (seen += count[best]) * 10 < lights; best--);
    for (int y = 15; y < 32 && lights; y++)
        for (int x = 0; x < 140; x++)
            if (LIGHT(pic[y][x]) >= best)
            {
                for (int k = 0; k < 3; k++)
                    sum[k] += pal[pic[y][x] * 4 + k];
                sum[3]++;
            }
#undef LIGHT
    for (int k = 0; k < 3 && sum[3] > 0; k++)
        g_label_rgb[k] = min(sum[k] / sum[3] / 255 * (g_menu ? 1.04f : 1.0f), 1.0f); /* the filter of the menu adds a little */

    BYTE* font = (BYTE*)0x83ADC8;
    int x = 104 + dx;
    for (const char* t = "Interface Scale"; *t; t++)
    {
        char one[2] = { *t, 0 };
        int len = 1;
        if (*t != ' ')
        {
            g_label = TRUE;
            my_letter(x, 226 + dy, one, font);
            g_label = FALSE;
        }
        x += char_width(*(int*)(font + 0x14), one, &len) + 1;
    }

    for (int y = 0; y < 50; y++)
        memcpy(g_box_shown[y], scr + (y0 + y) * pitch + x0, 140);
}

static void refresh_options(void* self, int dx, int dy)
{
    if (g_box)
    {
        int line = CUR_LINE(g_box);
        if (line != g_box_line && line >= 0 && line < STEPS)
        {
            g_box_line = line;
            g_box_touched = TRUE;
            set_scale(g_steps[line], FALSE); /* visible at once */
        }
        box_names(dx, dy);

        if (CHOSEN == 0xF5)
            set_scale(g_box_touched ? g_steps[g_box_line] : g_box_old, TRUE);
        else if (CHOSEN == 0xFF || CHOSEN == 0xF6)
            set_scale(g_box_old, FALSE);
        if (CHOSEN == 0xF5 || CHOSEN == 0xFF || CHOSEN == 0xF6)
            g_box = NULL;
    }
    ((THISPROC)0x47206A)(self);
}

static void __thiscall my_menu_options(void* self) { refresh_options(self, 0, 0); }
static void __thiscall my_game_options(void* self)
{
    refresh_options(self, (GI(REAL_LX) - 484) / 2 - 57, (GI(REAL_LY) - 425) / 2 - 166 + 14);
}

static const struct { DWORD site; DWORD target; void* hook; } g_sites[] =
{
    { 0x4E7B14, 0x485F63, my_hints },
    { 0x4E7AF9, 0x4BC3ED, my_chat },
    { 0x4A2902, 0x46EBD2, my_add_box },
    { 0x4A3361, 0x46EBD2, my_add_box },
    { 0x4A2D3C, 0x47206A, my_menu_options },
    { 0x4A367D, 0x47206A, my_game_options },
    { 0x4E7B19, 0x576337, my_orders },
    { 0x4720BC, 0x4C5777, my_cursor },
    { 0x4720F6, 0x4C5777, my_cursor },
    { 0x46AFC8, 0x47707C, my_letter },
    { 0x46B0E3, 0x47707C, my_letter },
    { 0x471DC3, 0x47707C, my_letter },
    { 0x471F83, 0x47707C, my_letter },
    { 0x4877ED, 0x47707C, my_letter },
    { 0x48780B, 0x47707C, my_letter },
    { 0x4720DA, 0x4C5A2A, my_show_cursor },
    { 0x4CE42B, 0x4C59E3, my_move_cursor },
    { 0x4CE9E4, 0x4CC6CF, my_escape },
    { 0x4E9EF5, 0x401222, my_view_frame },
    { 0x4EC66F, 0x401222, my_select_frame },
    { 0x4BC4EE, 0x474096, my_chat_bar },
    { 0x4BCA7E, 0x474281, my_chat_table },
    { 0x4D2EC0, 0x4C59E3, my_move_cursor },
    { 0x472100, 0x45F964, my_flip },
    { 0x4466A6, 0x4C8C00, my_ground },
    { 0x4A8E21, 0x474064, my_std_rect },
    { 0x4A8F3A, 0x474064, my_std_rect },
    { 0x4A8DDE, 0x474102, my_left_rect },
    { 0x4A8E07, 0x474134, my_right_rect },
};

/* Units, trees and fields are sorted by their line on the screen. The table has 2000 lines, 256 of them above
   the screen, so nothing was drawn below line 1743. Moves the tables to larger ones and doubles the number of
   pictures in one frame. */
#define LINES 4000
#define PICTURES 8192
static BYTE g_line_count[LINES + 4];
static WORD g_line_pic[LINES * 64], g_line_x[LINES * 64];
static BYTE g_pictures[(PICTURES + 2048) * 28];

static BOOL enlarge_sprite_tables()
{
    static const DWORD counts[] = { 0x4c9199, 0x4c93ba, 0x4c9450, 0x4c9459, 0x4c9826, 0x4c986a, 0x4c98a9, 0x4c98ed, 0x4c998a, 0x4ca0c8, 0x4ca417 };
    static const DWORD pics[] = { 0x4c9442, 0x4c9854, 0x4c98d7, 0x4c999b, 0x4c9fa2, 0x4ca0e3 };
    static const DWORD xs[] = { 0x4c944a, 0x4c9864, 0x4c98e7, 0x4c9995, 0x4c9fb3, 0x4ca0e9 };
    static const struct { DWORD at, add; } cache[] = {
        { 0x4c91e2, 0 }, { 0x4c9276, 0 }, { 0x4c9312, 0 }, { 0x4c93da, 0 }, { 0x4c9767, 0 }, { 0x4ca027, 0 }, { 0x4ca02e, 0x1b }, { 0x4ca069, 0 },
        { 0x4ca070, 0x1b }, { 0x4ca11e, 0x1b }, { 0x4ca1b0, 0x1b }, { 0x4ca246, 0x1b }, { 0x4ca24f, 0 }, { 0x4ca360, 0x13 }, { 0x4ca39e, 0 }, { 0x4ca3e9, 0 } };
    static const struct { DWORD at, old, val; } values[] = {
        { 0x4c9192, 0x1f4, LINES / 4 }, { 0x4c93af, 0x7cf, LINES - 1 }, { 0x4c9719, 0x7cf, LINES - 1 }, { 0x4c972e, 0x7cf, LINES - 1 },
        { 0x4c99b3, 0x7d0, LINES }, { 0x4ca342, 0x7cf, LINES - 1 }, { 0x4c9389, 0x1000, PICTURES }, { 0x4c96f2, 0x1000, PICTURES },
        { 0x4ca10e, 0xfff, PICTURES - 1 }, { 0x4ca1a0, 0xfff, PICTURES - 1 }, { 0x4ca236, 0xfff, PICTURES - 1 } };
    static const DWORD words[] = { 0x4c93aa, 0x4c9714, 0x4c9729 };
    DWORD old;
    BYTE* start = (BYTE*)0x4c9000;
#define EACH(a) for (int i = 0; i < sizeof(a) / sizeof(a[0]); i++)

    EACH(counts) if (*(DWORD*)counts[i] != 0x7f7574) return FALSE;
    EACH(pics) if (*(DWORD*)pics[i] != 0x75d370) return FALSE;
    EACH(xs) if (*(DWORD*)xs[i] != 0x7f7d48) return FALSE;
    EACH(cache) if (*(DWORD*)cache[i].at != 0x7db370 + cache[i].add) return FALSE;
    EACH(values) if (*(DWORD*)values[i].at != values[i].old) return FALSE;
    EACH(words) if (*(WORD*)words[i] != 0x7d0) return FALSE;

    if (!VirtualProtect(start, 0x1800, PAGE_EXECUTE_READWRITE, &old))
        return FALSE;

    EACH(counts) *(DWORD*)counts[i] = (DWORD)g_line_count;
    EACH(pics) *(DWORD*)pics[i] = (DWORD)g_line_pic;
    EACH(xs) *(DWORD*)xs[i] = (DWORD)g_line_x;
    EACH(cache) *(DWORD*)cache[i].at = (DWORD)g_pictures + cache[i].add;
    EACH(values) *(DWORD*)values[i].at = values[i].val;
    EACH(words) *(WORD*)words[i] = LINES;

    VirtualProtect(start, 0x1800, old, &old);
    FlushInstructionCache(GetCurrentProcess(), start, 0x1800);
    return TRUE;
}

/* The game loops with "jcxz" in 32 bit code. Rosetta 2 on Apple Silicon handles this rare instruction wrong and
   the game hangs with a black screen. Without the prefix it is "jecxz": the counters are small, the result is the same. */
static const DWORD g_jcxz[] =
{
    0x443749, 0x44376F, 0x443CEA, 0x4443D7, 0x444411, 0x4444A7, 0x4444E1, 0x444575, 0x4445BE, 0x444E81,
    0x444ECA, 0x47089E, 0x4708A6, 0x4709B1, 0x4709B9, 0x470AC4, 0x470ACC, 0x470BC9, 0x470BDE, 0x470CBB,
    0x470CC3, 0x474C55, 0x474E3C, 0x474EC7, 0x474EEE, 0x474F35, 0x475121, 0x4751B2, 0x4751DC, 0x47522D,
    0x47541D, 0x4754B8, 0x4754E4, 0x475537, 0x475731, 0x4757CB, 0x4757F8, 0x47584C, 0x475A3D, 0x475B04,
    0x475B5F, 0x475D51, 0x475DEA, 0x475E15, 0x475E6D, 0x476063, 0x476102, 0x47612F, 0x476189, 0x484FE7,
    0x48503E, 0x4C5429, 0x4C5431, 0x4C554C, 0x4C5556, 0x4C7082, 0x570E4C
};

static BOOL poke(DWORD addr, const char* old, const char* new, int len)
{
    DWORD prot;
    BYTE* p = (BYTE*)addr;
    if (memcmp(p, old, len) != 0 || !VirtualProtect(p, len, PAGE_EXECUTE_READWRITE, &prot))
        return FALSE;
    memcpy(p, new, len);
    VirtualProtect(p, len, prot, &prot);
    FlushInstructionCache(GetCurrentProcess(), p, len);
    return TRUE;
}

static void fix_code()
{
    for (int i = 0; i < sizeof(g_jcxz) / sizeof(g_jcxz[0]); i++)
        poke(g_jcxz[i], "\x67\xE3", "\x90\xE3", 2);

    /* the map scrolls down when the mouse is 12 pixels from the lower border, 6 are hard to reach with a trackpad */
    poke(0x4ED989, "\x83\xE8\x06", "\x83\xE8\x0C", 3);
}

void uis_init()
{
    if (g_ready || (DWORD)GetModuleHandleA(NULL) != 0x400000)
        return;

    IMAGE_NT_HEADERS* nt = (IMAGE_NT_HEADERS*)(0x400000 + ((IMAGE_DOS_HEADER*)0x400000)->e_lfanew);

    if (nt->FileHeader.TimeDateStamp != 0x3D622168)
        return;

    fix_code();

    for (int i = 0; i < sizeof(g_sites) / sizeof(g_sites[0]); i++)
    {
        BYTE* p = (BYTE*)g_sites[i].site;
        if (p[0] != 0xE8 || *(DWORD*)(p + 1) != g_sites[i].target - (g_sites[i].site + 5))
            return;
    }

    enlarge_sprite_tables();
    hook_text();

    InitializeCriticalSection(&g_cs);

    /* One more spare row in the buffer the ground is kept in. The game has one at 1024x768,
       at some heights none is left and freshly drawn ground wraps around into the visible part. */
    BYTE* rows = (BYTE*)0x4C6D21;
    DWORD prot;
    if (memcmp(rows, "\x83\xC0\x02\x0F\xAF\xC1", 6) == 0 && VirtualProtect(rows, 6, PAGE_EXECUTE_READWRITE, &prot))
    {
        rows[2] = 3;
        VirtualProtect(rows, 6, prot, &prot);
        FlushInstructionCache(GetCurrentProcess(), rows, 6);
    }

    for (int i = 0; i < sizeof(g_sites) / sizeof(g_sites[0]); i++)
    {
        BYTE* p = (BYTE*)g_sites[i].site;
        DWORD old;
        if (!VirtualProtect(p, 5, PAGE_EXECUTE_READWRITE, &old))
            return;
        *(DWORD*)(p + 1) = (DWORD)g_sites[i].hook - (g_sites[i].site + 5);
        VirtualProtect(p, 5, old, &old);
        FlushInstructionCache(GetCurrentProcess(), p, 5);
    }

    int k = GetPrivateProfileIntA("DMCR", "ui_scale", 0, g_config.ini_path);
    g_auto = k <= 0;
    g_scale = min(max(k, 100), 300);
    int notch_width = (int)GetPrivateProfileIntA("DMCR", "notch_width", -1, g_config.ini_path);
    g_notch_width = min(max(notch_width, -1), 900);
    g_arrow_y = min(max(GetPrivateProfileIntA("DMCR", "arrow_y", 55, g_config.ini_path), 0), 100);
    g_zoom_max = min(max(GetPrivateProfileIntA("DMCR", "zoom_max", 250, g_config.ini_path), 100), 400) / 100.0f;
    g_perf = GetPrivateProfileIntA("DMCR", "perf_log", 0, g_config.ini_path);
    g_ready = TRUE;
}

void uis_cycle()
{
    int next = 100;

    if (!g_ready)
        return;

    for (int i = STEPS - 1; i > 0; i--)
        if (g_steps[i] > g_scale)
            next = g_steps[i];

    set_scale(next, TRUE);
}


static BOOL active()
{
    return g_ready && g_published && g_w == g_ddraw.width && g_h == g_ddraw.height && (g_menu || GetTickCount() - g_frame_tick < 1000);
}

static void to_game(const OVERLAY* o, float x, float y, float* sx, float* sy)
{
    *sx = o->ax + (x - o->dx - o->ax) / o->k;
    *sy = o->ay + (y - o->dy - o->ay) / o->k;
}

static float clampf(float v, float lo, float hi) { return v < lo ? lo : v > hi ? hi : v; }
static float view_max_x() { return g_w - g_w / g_zoom; }
static float view_max_y() { return g_h - g_h / g_zoom; }
/* The whole picture of the chosen resolution is the farthest view. The closest one shows the same
   piece of the map at every resolution, so the pixels never get coarser than 2.5 at 2880. */
static float zoom_limit() { return max(g_zoom_max * g_w / 2880.0f, 1.0f); }
static BOOL zoomed() { return g_zoom_ok && g_n > 0 && g_zoom > 1.001f; }

static BOOL hit_test(int x, int y, OVERLAY* hit)
{
    float sx, sy;
    for (int i = g_n - 1; i >= 0; i--)
    {
        to_game(&g_ov[i], (float)x, (float)y, &sx, &sy);
        if (sx >= g_ov[i].src.left && sx < g_ov[i].src.right && sy >= g_ov[i].src.top && sy < g_ov[i].src.bottom)
        {
            *hit = g_ov[i];
            return TRUE;
        }
    }
    return FALSE;
}

static void convert(const OVERLAY* hit, BOOL buttons, int* x, int* y)
{
    float sx = (float)*x, sy = (float)*y;
    int rx = *x, ry = *y;

    if (hit)
        to_game(hit, sx, sy, &sx, &sy);
    else if (zoomed())
    {
        sx = g_vx + sx / g_zoom;
        sy = g_vy + sy / g_zoom;
    }

    *x = min(max((int)sx, 0), g_w - 1);
    *y = min(max((int)sy, 0), g_h - 1);

    /* at the border of the screen the enlarged view moves first, the game scrolls when it can't go on */
    if (zoomed() && !buttons && !g_modal)
    {
        if (rx < EDGE && g_vx > 0.5f) *x = max(*x, EDGE + 1);
        if (rx >= g_w - EDGE && g_vx < view_max_x() - 0.5f) *x = min(*x, g_w - EDGE - 2);
        if (ry < EDGE && g_vy > 0.5f) *y = max(*y, EDGE + 1);
        if (ry >= g_h - EDGE_BOTTOM && g_vy < view_max_y() - 0.5f) *y = min(*y, g_h - EDGE_BOTTOM - 2);
    }
}

/* The view can move under a resting mouse */
static void refresh_mouse()
{
    OVERLAY hit;

    if (!g_view_moved || !active())
        return;

    g_view_moved = FALSE;

    int x = g_raw_x, y = g_raw_y;
    BOOL found = g_dragging ? g_drag_scaled : hit_test(x, y, &hit);
    if (g_dragging && found)
        hit = g_drag;

    convert(found ? &hit : NULL, g_dragging, &x, &y);
    InterlockedExchange((LONG*)&g_ddraw.cursor.x, x);
    InterlockedExchange((LONG*)&g_ddraw.cursor.y, y);
    GI(MOUSE_X) = x;
    GI(MOUSE_Y) = y;
}

/* Screen position -> position the game expects. A drag keeps the mapping it was started with. */
void uis_map_mouse(UINT msg, WPARAM wParam, int* x, int* y)
{
    BOOL found;
    OVERLAY hit;

    if (!g_ready)
        return;

    InterlockedExchange(&g_raw_x, *x);
    InterlockedExchange(&g_raw_y, *y);

    EnterCriticalSection(&g_cs);

    WORD keys = LOWORD(wParam);
    BOOL buttons = (keys & (MK_LBUTTON | MK_RBUTTON | MK_MBUTTON)) != 0;
    BOOL up = msg == WM_LBUTTONUP || msg == WM_RBUTTONUP || msg == WM_MBUTTONUP;

    if (!active())
    {
        g_dragging = FALSE;
        LeaveCriticalSection(&g_cs);
        return;
    }

    if (g_dragging && (buttons || up))
    {
        found = g_drag_scaled;
        hit = g_drag;
    }
    else
    {
        found = hit_test(*x, *y, &hit);
    }

    if (buttons && !g_dragging)
    {
        g_dragging = TRUE;
        g_drag_scaled = found;
        if (found)
            g_drag = hit;
    }
    else if (!buttons)
    {
        g_dragging = FALSE;
    }

    /* the game centres the place chosen on the minimap */
    if (found && (keys & MK_LBUTTON) && zoomed() && hit.src.right == g_w && hit.src.bottom == g_h)
    {
        g_vx = view_max_x() / 2;
        g_vy = view_max_y() / 2;
    }

    convert(found ? &hit : NULL, buttons || up, x, y);
    LeaveCriticalSection(&g_cs);
}

/* Returns TRUE if the wheel was used to zoom */
BOOL uis_wheel(int delta)
{
    BOOL used = FALSE;

    if (!g_ready)
        return FALSE;

    EnterCriticalSection(&g_cs);
    if (active() && g_zoom_ok && g_n > 0 && !g_modal)
    {
        g_zoom_to = clampf(g_zoom_to * powf(2.0f, delta / 480.0f), 1.0f, zoom_limit());
        used = TRUE;
    }
    LeaveCriticalSection(&g_cs);
    return used;
}

/* Called for every picture */
static void move_view()
{
    LARGE_INTEGER now, freq;
    QueryPerformanceCounter(&now);
    QueryPerformanceFrequency(&freq);
    float dt = clampf((float)((now.QuadPart - g_last_move.QuadPart) / (double)freq.QuadPart), 0.0f, 0.05f);
    g_last_move = now;

    float oz = g_zoom, ox = g_vx, oy = g_vy;
    float rx = (float)g_raw_x, ry = (float)g_raw_y;

    if (g_zoom != g_zoom_to)
    {
        float z = g_zoom * powf(g_zoom_to / g_zoom, 1.0f - expf(-14.0f * dt));
        if (fabsf(z - g_zoom_to) < 0.0005f)
            z = g_zoom_to;
        /* the place under the mouse stays where it is */
        g_vx += rx / g_zoom - rx / z;
        g_vy += ry / g_zoom - ry / z;
        g_zoom = z;
    }

    if (zoomed() && !g_modal && !(g_dragging && g_drag_scaled) && GetForegroundWindow() == g_ddraw.hwnd)
    {
        float step = 1400.0f * dt;
        if (rx < EDGE) g_vx -= step;
        if (rx >= g_w - EDGE) g_vx += step;
        if (ry < EDGE) g_vy -= step;
        if (ry >= g_h - EDGE_BOTTOM) g_vy += step;
    }

    g_vx = clampf(g_vx, 0.0f, view_max_x());
    g_vy = clampf(g_vy, 0.0f, view_max_y());

    if (oz != g_zoom || ox != g_vx || oy != g_vy)
        g_view_moved = TRUE;
}

/* ---- OpenGL ---- */

typedef struct { GLuint id; GLint size, scale, uv; } PROGRAM;

static PROGRAM g_sharp, g_smooth;
static BOOL g_v3, g_gl_ok;
static GLuint g_tex[2];
static int g_tex_w, g_tex_h;
static DWORD g_ui_seq, g_base_seq;
static int g_pal[256];
static DWORD* g_rgba;
static size_t g_rgba_size;
static void(APIENTRY* x_glScissor)(GLint, GLint, GLsizei, GLsizei);
static void(APIENTRY* x_glDisable)(GLenum);
static void(APIENTRY* x_glBlendFunc)(GLenum, GLenum);

/* sharp picture: blended only at the pixel borders */
#define SHARP(TEX, OUT) \
    "void main()\n{\n" \
    "    vec2 p = TEX0 * TextureSize - 0.5;\n" \
    "    vec2 i = floor(p);\n" \
    "    vec2 f = clamp((p - i - 0.5) * Scale + 0.5, 0.0, 1.0);\n" \
    "    " OUT " = " TEX "(Texture, (i + 0.5 + f) / TextureSize);\n}\n"

static char g_vert130[] =
    "#version 130\n"
    "uniform vec2 TexScale;\n"
    "uniform vec2 TextureSize;\n"
    "out vec2 TEX0;\nout vec4 TEX1;\nout vec4 TEX2;\nout vec4 TEX3;\nout vec4 TEX4;\nout vec4 TEX5;\nout vec4 TEX6;\nout vec4 TEX7;\n"
    "void main()\n{\n"
    "    vec2 t = vec2((gl_VertexID == 1 || gl_VertexID == 2) ? 1.0 : 0.0, gl_VertexID >= 2 ? 1.0 : 0.0);\n"
    "    gl_Position = vec4(t.x * 2.0 - 1.0, 1.0 - t.y * 2.0, 0.0, 1.0);\n"
    "    TEX0 = t * TexScale;\n"
    "    float dx = 1.0 / TextureSize.x;\n    float dy = 1.0 / TextureSize.y;\n"
    "    TEX1 = TEX0.xxxy + vec4(-dx, 0, dx, -2.0 * dy);\n"
    "    TEX2 = TEX0.xxxy + vec4(-dx, 0, dx, -dy);\n"
    "    TEX3 = TEX0.xxxy + vec4(-dx, 0, dx, 0);\n"
    "    TEX4 = TEX0.xxxy + vec4(-dx, 0, dx, dy);\n"
    "    TEX5 = TEX0.xxxy + vec4(-dx, 0, dx, 2.0 * dy);\n"
    "    TEX6 = TEX0.xyyy + vec4(-2.0 * dx, -dy, 0, dy);\n"
    "    TEX7 = TEX0.xyyy + vec4(2.0 * dx, -dy, 0, dy);\n}\n";

static char g_frag130[] =
    "#version 130\n"
    "uniform sampler2D Texture;\nuniform vec2 TextureSize;\nuniform float Scale;\n"
    "in vec2 TEX0;\nout vec4 FragColor;\n"
    SHARP("texture", "FragColor");

static char g_vert110[] =
    "#version 110\n"
    "varying vec2 TEX0;\n"
    "void main()\n{\n    gl_Position = ftransform();\n    TEX0 = gl_MultiTexCoord0.xy;\n}\n";

static char g_frag110[] =
    "#version 110\n"
    "uniform sampler2D Texture;\nuniform vec2 TextureSize;\nuniform float Scale;\n"
    "varying vec2 TEX0;\n"
    SHARP("texture2D", "gl_FragColor");

/* enlarged map: palette lookup and Catmull-Rom filter without halos */
static char g_vert_map[] =
    "#version 130\n"
    "uniform vec4 View;\nout vec2 P;\n"
    "void main()\n{\n"
    "    vec2 t = vec2((gl_VertexID == 1 || gl_VertexID == 2) ? 1.0 : 0.0, gl_VertexID >= 2 ? 1.0 : 0.0);\n"
    "    gl_Position = vec4(t.x * 2.0 - 1.0, 1.0 - t.y * 2.0, 0.0, 1.0);\n"
    "    P = View.xy + t * View.zw;\n}\n";

static char g_frag_map[] =
    "#version 130\n"
    "uniform sampler2D Texture;\nuniform sampler2D Palette;\nuniform vec2 TextureSize;\n"
    "in vec2 P;\nout vec4 FragColor;\n"
    "vec3 px(ivec2 c)\n{\n"
    "    c = clamp(c, ivec2(0), ivec2(TextureSize) - 1);\n"
    "    return texelFetch(Palette, ivec2(int(texelFetch(Texture, c, 0).r * 255.0 + 0.5), 0), 0).rgb;\n}\n"
    "vec4 w(float f)\n{\n"
    "    return vec4(((-0.5 * f + 1.0) * f - 0.5) * f, (1.5 * f - 2.5) * f * f + 1.0,\n"
    "        ((-1.5 * f + 2.0) * f + 0.5) * f, (0.5 * f - 0.5) * f * f);\n}\n"
    "vec3 row(ivec2 i, vec4 k, vec3 a, vec3 b)\n{\n"
    "    return px(i + ivec2(-1, 0)) * k.x + a * k.y + b * k.z + px(i + ivec2(2, 0)) * k.w;\n}\n"
    "void main()\n{\n"
    "    vec2 q = P - 0.5;\n    vec2 b = floor(q);\n    ivec2 i = ivec2(b);\n"
    "    vec4 kx = w(q.x - b.x);\n    vec4 ky = w(q.y - b.y);\n"
    "    vec3 c00 = px(i), c10 = px(i + ivec2(1, 0)), c01 = px(i + ivec2(0, 1)), c11 = px(i + ivec2(1, 1));\n"
    "    vec3 c = row(i, kx, c00, c10) * ky.y + row(i + ivec2(0, 1), kx, c01, c11) * ky.z\n"
    "        + row(i + ivec2(0, -1), kx, px(i + ivec2(0, -1)), px(i + ivec2(1, -1))) * ky.x\n"
    "        + row(i + ivec2(0, 2), kx, px(i + ivec2(0, 2)), px(i + ivec2(1, 2))) * ky.w;\n"
    "    vec3 lo = min(min(c00, c10), min(c01, c11)), hi = max(max(c00, c10), max(c01, c11));\n"
    "    FragColor = vec4(clamp(c, lo, hi), 1.0);\n}\n";

static char g_frag_text[] =
    "#version 130\n"
    "uniform sampler2D Texture;\nuniform vec2 TextureSize;\nuniform vec4 Color;\n"
    "in vec2 P;\nout vec4 FragColor;\n"
    "vec4 w(float f)\n{\n"
    "    return vec4(((-0.5 * f + 1.0) * f - 0.5) * f, (1.5 * f - 2.5) * f * f + 1.0,\n"
    "        ((-1.5 * f + 2.0) * f + 0.5) * f, (0.5 * f - 0.5) * f * f);\n}\n"
    "vec4 row(ivec2 i)\n{\n"
    "    return vec4(texelFetch(Texture, i + ivec2(-1, 0), 0).a, texelFetch(Texture, i, 0).a,\n"
    "        texelFetch(Texture, i + ivec2(1, 0), 0).a, texelFetch(Texture, i + ivec2(2, 0), 0).a);\n}\n"
    "void main()\n{\n"
    "    vec4 c = texture(Texture, P / TextureSize);\n"
    "    if (Color.a > 1.5)\n    {\n"
    "        vec2 q = P - 0.5;\n        vec2 b = floor(q);\n        ivec2 i = ivec2(b);\n"
    "        vec4 kx = w(q.x - b.x);\n"
    "        float a = dot(w(q.y - b.y), vec4(dot(row(i + ivec2(0, -1)), kx), dot(row(i), kx),\n"
    "            dot(row(i + ivec2(0, 1)), kx), dot(row(i + ivec2(0, 2)), kx)));\n"
    "        c.a = Color.a > 2.5 ? smoothstep(0.05, 0.5, a) : smoothstep(0.2, 0.72, a);\n    }\n"
    "    else if (Color.a > 0.75)\n        c.a = pow(c.a, 0.45);\n" /* romBig is pale */
    "    FragColor = vec4(c.rgb * Color.rgb, c.a);\n}\n";

/* Pictures of the menu. Labels and buttons are drawn on them, so strong edges are made steeper
   between the darkest and the brightest neighbour: letters stay sharp, soft shades stay soft. */
static char g_frag_pic[] =
    "#version 130\n"
    "uniform sampler2D Texture;\nuniform vec2 TextureSize;\n"
    "in vec2 P;\nout vec4 FragColor;\n"
    "const vec3 Y = vec3(0.3, 0.59, 0.11);\n"
    "vec4 w(float f)\n{\n"
    "    return vec4(((-0.5 * f + 1.0) * f - 0.5) * f, (1.5 * f - 2.5) * f * f + 1.0,\n"
    "        ((-1.5 * f + 2.0) * f + 0.5) * f, (0.5 * f - 0.5) * f * f);\n}\n"
    "void main()\n{\n"
    "    vec2 q = P - 0.5;\n    vec2 b = floor(q);\n    ivec2 i = ivec2(b), last = ivec2(TextureSize) - 1;\n"
    "    vec4 kx = w(q.x - b.x), ky = w(q.y - b.y);\n"
    "    vec4 dark = vec4(0.0, 0.0, 0.0, 9.0), light = vec4(0.0, 0.0, 0.0, -9.0);\n"
    "    vec3 c = vec3(0.0);\n"
    "    for (int y = 0; y < 4; y++)\n    {\n"
    "        for (int x = 0; x < 4; x++)\n        {\n"
    "            vec3 t = texelFetch(Texture, clamp(i + ivec2(x - 1, y - 1), ivec2(0), last), 0).rgb;\n"
    "            c += t * (kx[x] * ky[y]);\n"
    "            if ((x == 0 || x == 3) && (y == 0 || y == 3))\n                continue;\n"
    "            float l = dot(t, Y);\n"
    "            if (l < dark.a) dark = vec4(t, l);\n"
    "            if (l > light.a) light = vec4(t, l);\n"
    "        }\n    }\n"
    "    float d = light.a - dark.a;\n"
    "    float t = clamp((dot(c, Y) - dark.a) / max(d, 0.004), 0.0, 1.0);\n"
    "    c += (light.rgb - dark.rgb) * ((smoothstep(0.2, 0.8, t) - t) * clamp((d - 0.137) / 0.235, 0.0, 1.0));\n"
    "    FragColor = vec4(clamp(c, min(dark.rgb, light.rgb), max(dark.rgb, light.rgb)), 1.0);\n}\n";

static GLuint g_pic;
static GLint g_pic_view, g_pic_size;
static GLuint g_text, g_text_tex;
static GLint g_text_view, g_text_size, g_text_color;
static BOOL g_atlas_sent;
static GLuint g_map;
static GLint g_map_view, g_map_size;

static void setup_program(PROGRAM* p, GLuint id)
{
    memset(p, 0, sizeof(*p));
    p->id = id;
    if (!id)
        return;
    glUseProgram(id);
    glUniform1i(glGetUniformLocation(id, "Texture"), 0);
    p->size = glGetUniformLocation(id, "TextureSize");
    p->scale = glGetUniformLocation(id, "Scale");
    p->uv = glGetUniformLocation(id, "TexScale");
    glUseProgram(0);
}

void uis_gl_create(BOOL version3, BOOL core_profile)
{
    g_gl_ok = FALSE;
    g_zoom_ok = FALSE;
    g_map = g_text = 0;
    g_atlas_sent = g_text_gl = g_menu_gl = FALSE;
    g_menu_plain = TRUE;
    g_tex_w = g_tex_h = 0;
    g_ui_seq = g_base_seq = 0;

    if (!g_ready || g_ddraw.bpp != 8 || !glUniform2fv || !glUniform1f || !glUniform1i || !glActiveTexture)
        return;

    HMODULE gl = GetModuleHandleA("opengl32.dll");
    x_glScissor = (void*)real_GetProcAddress(gl, "glScissor");
    x_glDisable = (void*)real_GetProcAddress(gl, "glDisable");
    x_glBlendFunc = (void*)real_GetProcAddress(gl, "glBlendFunc");

    if (!x_glScissor || !x_glDisable || !x_glBlendFunc)
        return;

    g_v3 = version3;
    setup_program(&g_sharp, version3 ?
        oglu_build_program(g_vert130, g_frag130, core_profile) :
        oglu_build_program(g_vert110, g_frag110, FALSE));
    setup_program(&g_smooth, 0);

    if (version3 && glUniform4fv && (g_map = oglu_build_program(g_vert_map, g_frag_map, core_profile)))
    {
        glUseProgram(g_map);
        glUniform1i(glGetUniformLocation(g_map, "Texture"), 0);
        glUniform1i(glGetUniformLocation(g_map, "Palette"), 1);
        g_map_view = glGetUniformLocation(g_map, "View");
        g_map_size = glGetUniformLocation(g_map, "TextureSize");
        glUseProgram(0);

        if ((g_text = oglu_build_program(g_vert_map, g_frag_text, core_profile)))
        {
            glUseProgram(g_text);
            glUniform1i(glGetUniformLocation(g_text, "Texture"), 0);
            g_text_view = glGetUniformLocation(g_text, "View");
            g_text_size = glGetUniformLocation(g_text, "TextureSize");
            g_text_color = glGetUniformLocation(g_text, "Color");
            glUseProgram(0);
            glGenTextures(1, &g_text_tex);
            g_text_gl = TRUE;

            if ((g_pic = oglu_build_program(g_vert_map, g_frag_pic, core_profile)))
            {
                glUseProgram(g_pic);
                glUniform1i(glGetUniformLocation(g_pic, "Texture"), 0);
                g_pic_view = glGetUniformLocation(g_pic, "View");
                g_pic_size = glGetUniformLocation(g_pic, "TextureSize");
                glUseProgram(0);
                g_menu_gl = TRUE;
            }
        }
    }

    if (version3)
    {
        /* edge smoothing for enlarged parts, transparency added */
        static const char last[] = "FragColor.xyz = res;";
        static const char alpha[] =
            "vec2 q = texCoord * TextureSize - 0.5; vec2 qi = floor(q); vec2 qf = q - qi;\n"
            "vec2 o1 = (qi + 0.5) / TextureSize; vec2 od = 1.0 / TextureSize;\n"
            "vec4 aa = vec4(texture(Texture, o1).a, texture(Texture, o1 + vec2(od.x, 0.0)).a,\n"
            "    texture(Texture, o1 + vec2(0.0, od.y)).a, texture(Texture, o1 + od).a);\n"
            "float lo = min(min(aa.x, aa.y), min(aa.z, aa.w)), hi = max(max(aa.x, aa.y), max(aa.z, aa.w));\n"
            "float al = mix(mix(aa.x, aa.y, qf.x), mix(aa.z, aa.w, qf.x), qf.y);\n"
            "FragColor.a = hi - lo > 0.01 ? lo + (hi - lo) * smoothstep(0.3, 0.7, (al - lo) / (hi - lo)) : al;\n";
        char* pos = strstr(XBR_LV2_FRAG_SHADER, last);
        char* src = pos ? calloc(strlen(XBR_LV2_FRAG_SHADER) + sizeof(alpha) + 16, 1) : NULL;

        if (src)
        {
            size_t cut = pos - XBR_LV2_FRAG_SHADER + sizeof(last) - 1;
            memcpy(src, XBR_LV2_FRAG_SHADER, cut);
            strcat(src, "\n");
            strcat(src, alpha);
            strcat(src, pos + sizeof(last) - 1);
            setup_program(&g_smooth, oglu_build_program(g_vert130, src, core_profile));
            free(src);
        }
    }

    if (!g_sharp.id)
        return;

    glGenTextures(2, g_tex);
    for (int i = 0; i < 2; i++)
    {
        glBindTexture(GL_TEXTURE_2D, g_tex[i]);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_S, GL_CLAMP_TO_EDGE);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_T, GL_CLAMP_TO_EDGE);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_LINEAR);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_LINEAR);
    }
    glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA8, CUR * 2, CUR * 2, 0, GL_RGBA, GL_UNSIGNED_BYTE, 0);
    glBindTexture(GL_TEXTURE_2D, 0);
    g_gl_ok = TRUE;
    g_zoom_ok = g_map != 0;
}

/* Returns the picture without the moved interface parts and keeps it locked, NULL if the normal picture is to be used */
const BYTE* uis_lock_base(BOOL* changed)
{
    if (!g_gl_ok)
        return NULL;

    EnterCriticalSection(&g_cs);

    /* something else than the menu has drawn on the screen: a film, a picture shown while loading */
    if (g_menu && GetTickCount() - g_frame_tick > 250 && primary_sum() != g_menu_sum)
        g_menu = g_published = FALSE;

    if (!active())
    {
        LeaveCriticalSection(&g_cs);
        g_base_seq = 0;
        return NULL;
    }

    *changed = g_base_seq != g_seq;
    g_base_seq = g_seq;
    return g_base;
}

/* TRUE if the picture on the screen is up to date and does not have to be drawn again */
static int g_menu_pal[256];
static LONG g_drawn_seq, g_drawn_x, g_drawn_y;
static DWORD g_drawn_tick;
static BOOL g_drawn;

BOOL uis_is_idle()
{
    BOOL idle = FALSE;
    if (!g_ready || !g_gl_ok || !g_drawn || !g_ddraw.primary || !g_ddraw.primary->palette || g_ddraw.bpp != 8)
        return FALSE;

    EnterCriticalSection(&g_cs);
    if (active())
    {
        DWORD now = GetTickCount();
        idle = g_drawn_seq == g_seq && g_drawn_x == g_raw_x && g_drawn_y == g_raw_y && g_zoom == g_zoom_to && !g_view_moved
            && now - g_drawn_tick < 250 && now - g_frame_tick < 250 && !g_menu_plain
            && memcmp(g_menu ? g_menu_pal : g_pal, g_ddraw.primary->palette->data_bgr, sizeof(g_pal)) == 0;
    }
    LeaveCriticalSection(&g_cs);
    return idle;
}

/* The ordinary picture is to be shown. TRUE if it is only the plain background of the interface */
BOOL uis_is_plain()
{
    static DWORD since;
    int key = 0, all = 0;

    if (!g_ready || !g_ddraw.primary || g_ddraw.bpp != 8 || !g_ddraw.primary->surface)
        return FALSE;

    for (DWORD y = 3; y < g_ddraw.primary->height; y += 8)
        for (DWORD x = 3; x < g_ddraw.primary->width; x += 8, all++)
            key += ((const BYTE*)g_ddraw.primary->surface)[y * g_ddraw.primary->pitch + x] == KEY;

    if (key * 50 < all)
    {
        since = 0;
        return FALSE;
    }
    if (!since)
        since = GetTickCount() | 1;
    return GetTickCount() - since < 15000;
}

void uis_unlock_base()
{
    LeaveCriticalSection(&g_cs);
}

/* Palette picture on the plain background -> RGBA with transparency */
static void convert_pixels(const BYTE* pic, int w, int h, int l, int t, int r, int b, const int* pal, DWORD* out)
{
    int n = r - l, m = b - t;

    for (int y = t; y < b; y++)
    {
        const BYTE* f = pic + y * w;
        DWORD* d = out + (y - t) * n;

        for (int x = l; x < r; x++, d++)
        {
            *d = 0;
            if (f[x] == KEY)
                continue;
            int k = g_mark_of[f[x]] ? shadow_at(pic, w, h, x, y) : 0;
            *d = k ? (DWORD)(255 * (1.0f - mark_light(k - 1))) << 24 : 0xFF000000 | (pal[f[x]] & 0xFFFFFF);
        }
    }

    /* transparent pixels next to an element take its colour, so edges stay clean when they are smoothed */
    for (int y = 0; y < m; y++)
    {
        for (int x = 0; x < n; x++)
        {
            DWORD* d = out + y * n + x;
            if (*d) continue;
            DWORD c = 0;
            if (x > 0 && (d[-1] >> 24) == 255) c = d[-1];
            else if (x < n - 1 && (d[1] >> 24) == 255) c = d[1];
            else if (y > 0 && (d[-n] >> 24) == 255) c = d[-n];
            else if (y < m - 1 && (d[n] >> 24) == 255) c = d[n];
            *d = c & 0xFFFFFF;
        }
    }
}

/* The menu has only 256 colours, the missing ones are imitated with grain. Neighbours of a similar colour
   are mixed, edges stay, then the picture gets a little sharper. */
static BYTE g_like[256][256];
static BYTE* g_menu_last;           /* picture and colours the texture was made of */
static int g_menu_w, g_menu_h;
static short* g_menu_soft;
static DWORD g_menu_pal_tick;

static void soft_row(const BYTE* pic, const int* pal, int w, int h, int y, short* out)
{
    static const BYTE space[3][3] = { { 64, 45, 16 }, { 45, 32, 11 }, { 16, 11, 0 } };
    const BYTE* rows[5];
    for (int i = 0; i < 5; i++)
        rows[i] = pic + min(max(y + i - 2, 0), h - 1) * w;

    for (int x = 0; x < w; x++, out += 3)
    {
        const BYTE* like = g_like[rows[2][x]];
        unsigned r = 0, g = 0, b = 0, sum = 0;

        for (int dx = -2; dx <= 2; dx++)
        {
            int sx = x + dx;
            if (sx < 0 || sx >= w)
                continue;
            for (int i = 0; i < 5; i++)
            {
                unsigned k = space[abs(i - 2)][abs(dx)] * like[rows[i][sx]];
                if (!k)
                    continue;
                unsigned c = pal[rows[i][sx]];
                r += (c & 255) * k; g += (c >> 8 & 255) * k; b += (c >> 16 & 255) * k;
                sum += k;
            }
        }
        /* eight times the value */
        out[0] = (short)(r / (sum >> 3)); out[1] = (short)(g / (sum >> 3)); out[2] = (short)(b / (sum >> 3));
    }
}

static void sharp_row(const short* pic, int w, int h, int y, DWORD* out)
{
    const short* a = pic + max(y - 1, 0) * w * 3, *m = pic + y * w * 3, *z = pic + min(y + 1, h - 1) * w * 3;

    for (int x = 0; x < w; x++)
    {
        int l = max(x - 1, 0) * 3, c = x * 3, r = min(x + 1, w - 1) * 3, v[3];
        for (int k = 0; k < 3; k++)
        {
            /* 0.3 0.05 weights of a small blur, times 256 */
            int blur = m[c + k] * 77 + (m[l + k] + m[r + k] + a[c + k] + z[c + k]) * 32 + (a[l + k] + a[r + k] + z[l + k] + z[r + k]) * 13;
            v[k] = min(max((m[c + k] * 256 + (m[c + k] * 257 - blur) * 90 / 256 + 1024) >> 11, 0), 255);
        }
        out[x] = 0xFF000000 | v[2] << 16 | v[1] << 8 | v[0];
    }
}

static void upload_menu(const int* pal)
{
    int w = g_w, h = g_h;
    DWORD now = GetTickCount();

    if (g_menu_w != w || g_menu_h != h || !g_menu_last)
    {
        free(g_menu_last); free(g_menu_soft);
        g_menu_last = malloc(w * h);
        g_menu_soft = malloc(w * h * 3 * sizeof(short));
        g_menu_w = w; g_menu_h = h;
        g_menu_plain = TRUE;
        memset(g_menu_pal, 0, sizeof(g_menu_pal));
    }

    size_t need = max((g_w + 4) * (g_h + 4), CUR * CUR * 4) * sizeof(DWORD);
    if (g_rgba_size < need)
    {
        free(g_rgba);
        g_rgba = malloc(need);
        g_rgba_size = g_rgba ? need : 0;
    }
    if (!g_menu_last || !g_menu_soft || !g_rgba)
        return;

    if (g_tex_w != w || g_tex_h != h)
    {
        glBindTexture(GL_TEXTURE_2D, g_tex[0]);
        glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA8, w, h, 0, GL_RGBA, GL_UNSIGNED_BYTE, 0);
        g_tex_w = w;
        g_tex_h = h;
        g_ui_seq = 0;
        g_menu_plain = TRUE;
    }

    BOOL recolour = memcmp(g_menu_pal, pal, sizeof(g_menu_pal)) != 0;
    if (g_ui_seq == g_seq && !recolour && !(g_menu_plain && now - g_menu_pal_tick > 60))
        return;
    g_ui_seq = g_seq;

    if (recolour)
    {
        memcpy(g_menu_pal, pal, sizeof(g_menu_pal));
        g_menu_pal_tick = now;
    }

    glBindTexture(GL_TEXTURE_2D, g_tex[0]);
    if (now - g_menu_pal_tick <= 60)
    {
        /* the screen is getting darker or lighter, no time for more */
        for (int i = 0; i < w * h; i++)
            g_rgba[i] = 0xFF000000 | pal[g_show[i]];
        glTexSubImage2D(GL_TEXTURE_2D, 0, 0, 0, w, h, GL_RGBA, GL_UNSIGNED_BYTE, g_rgba);
        g_menu_plain = TRUE;
    }
    else
    {
        BOOL all = g_menu_plain;
        if (all)
        {
            for (int a = 0; a < 256; a++)
                for (int b = 0; b < 256; b++)
                {
                    int d = 0;
                    for (int k = 0; k < 24; k += 8)
                    {
                        int e = (pal[a] >> k & 255) - (pal[b] >> k & 255);
                        d += e * e;
                    }
                    g_like[a][b] = d > 2400 ? 0 : (BYTE)(255 * expf(-d / 392.0f) + 0.5f);
                }
            g_menu_plain = FALSE;
        }

        for (int y = 0; y < h; )
        {
            if (!all && memcmp(g_menu_last + y * w, g_show + y * w, w) == 0)
            {
                y++;
                continue;
            }
            int end = y + 1, last = y; /* changed rows, small gaps included */
            while (end < h && end - last < 8)
            {
                if (all || memcmp(g_menu_last + end * w, g_show + end * w, w) != 0)
                    last = end;
                end++;
            }
            int t = max(y - 2, 0), b = min(last + 3, h);
            for (int i = t; i < b; i++)
                soft_row(g_show, pal, w, h, i, g_menu_soft + i * w * 3);
            t = max(t - 1, 0); b = min(b + 1, h);
            for (int i = t; i < b; i++)
                sharp_row(g_menu_soft, w, h, i, g_rgba + (i - t) * w);
            glTexSubImage2D(GL_TEXTURE_2D, 0, 0, t, w, b - t, GL_RGBA, GL_UNSIGNED_BYTE, g_rgba);
            y = last + 1;
        }
        memcpy(g_menu_last, g_show, w * h);
    }

    for (int i = 0; i < CUR * CUR * 4; i++)
        g_rgba[i] = g_cursor[i] == KEY ? 0 : 0xFF000000 | pal[g_cursor[i]];
    for (int y = 1; y < CUR * 2 - 1; y++) /* clean edges */
        for (int x = 1; x < CUR * 2 - 1; x++)
        {
            DWORD* d = g_rgba + y * CUR * 2 + x, c = 0;
            if (*d) continue;
            if (d[-1] >> 24) c = d[-1]; else if (d[1] >> 24) c = d[1]; else if (d[-CUR * 2] >> 24) c = d[-CUR * 2]; else if (d[CUR * 2] >> 24) c = d[CUR * 2];
            *d = c & 0xFFFFFF;
        }
    glBindTexture(GL_TEXTURE_2D, g_tex[1]);
    glTexSubImage2D(GL_TEXTURE_2D, 0, 0, 0, CUR * 2, CUR * 2, GL_RGBA, GL_UNSIGNED_BYTE, g_rgba);
}

static void upload(const int* pal)
{
    if (g_menu)
    {
        upload_menu(pal);
        return;
    }
    if (g_menu_last)
    {
        free(g_menu_last);
        g_menu_last = NULL;
        g_ui_seq = 0;
    }

    if (g_tex_w != g_w || g_tex_h != g_h)
    {
        glBindTexture(GL_TEXTURE_2D, g_tex[0]);
        glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA8, g_w, g_h, 0, GL_RGBA, GL_UNSIGNED_BYTE, 0);
        g_tex_w = g_w;
        g_tex_h = g_h;
        g_ui_seq = 0;
    }

    if (g_ui_seq == g_seq && memcmp(g_pal, pal, sizeof(g_pal)) == 0)
        return;

    size_t need = max((g_w + 4) * (g_h + 4), CUR * CUR * 4) * sizeof(DWORD);
    if (g_rgba_size < need)
    {
        free(g_rgba);
        g_rgba = malloc(need);
        g_rgba_size = g_rgba ? need : 0;
    }
    if (!g_rgba)
        return;

    /* what the texture was made of, parts that are the same are not sent again */
    static BYTE* sent;
    static int sent_w, sent_h;
    if (sent_w != g_w || sent_h != g_h || !sent)
    {
        free(sent);
        sent = malloc(g_w * g_h);
        sent_w = g_w;
        sent_h = g_h;
        g_ui_seq = 0;
    }
    if (!sent)
        return;
    if (g_ui_seq == 0 || memcmp(g_pal, pal, sizeof(g_pal)) != 0)
        for (int i = 0; i < g_w * g_h; i++)
            sent[i] = ~g_show[i];

    g_ui_seq = g_seq;
    memcpy(g_pal, pal, sizeof(g_pal));
    glBindTexture(GL_TEXTURE_2D, g_tex[0]);

    for (int i = 0; i < g_n; i++)
    {
        const RECT* q = &g_ov[i].src;
        RECT rc = { max(q->left - 2, 0), max(q->top - 2, 0), min(q->right + 2, g_w), min(q->bottom + 2, g_h) };
        BOOL same = TRUE;
        for (int y = rc.top; y < rc.bottom && same; y++)
            same = memcmp(sent + y * g_w + rc.left, g_show + y * g_w + rc.left, rc.right - rc.left) == 0;
        if (same)
            continue;
        for (int y = rc.top; y < rc.bottom; y++)
            memcpy(sent + y * g_w + rc.left, g_show + y * g_w + rc.left, rc.right - rc.left);
        convert_pixels(g_show, g_w, g_h, rc.left, rc.top, rc.right, rc.bottom, pal, g_rgba);
        glTexSubImage2D(GL_TEXTURE_2D, 0, rc.left, rc.top, rc.right - rc.left, rc.bottom - rc.top, GL_RGBA, GL_UNSIGNED_BYTE, g_rgba);
    }

    convert_pixels(g_cursor, CUR * 2, CUR * 2, 0, 0, CUR * 2, CUR * 2, pal, g_rgba);

    glBindTexture(GL_TEXTURE_2D, g_tex[1]);
    glTexSubImage2D(GL_TEXTURE_2D, 0, 0, 0, CUR * 2, CUR * 2, GL_RGBA, GL_UNSIGNED_BYTE, g_rgba);
}

static int rnd(float v);

/* Letters of one element, its scissor rectangle is already set */
static void draw_letters(const OVERLAY* o, const int* pal, float ox, float oy, int vx, int vy, int vh, float px, float py)
{
    BOOL started = FALSE;

    for (int n = g_nletters * 2 - 1; n >= 0; n--) /* shadows first, then all letters */
    {
        const LETTER* l = &g_letters[n % g_nletters];
        BOOL shadow = n >= g_nletters;
        if (shadow && (l->pair >= PAIRS || !g_pairs[l->pair].shade))
            continue;

        /* a letter can lie on the border of two layers, each one shows its part */
        if (l->x + l->w + 8 <= o->src.left || l->x - 4 >= o->src.right || l->y + l->h + 4 <= o->src.top || l->y - 4 >= o->src.bottom)
            continue;

        const PAIR* q = l->pair < PAIRS ? &g_pairs[l->pair] : NULL;
        const GLYPH* g = q ? &g_high[q->high].g[l->ch] : NULL;
        if (q && (!g->px || !g->adv))
            continue;

        if (!started)
        {
            float size[2] = { ATLAS_W, ATLAS_H };
            started = TRUE;
            glUseProgram(g_text);
            glBindTexture(GL_TEXTURE_2D, g_text_tex);
            glUniform2fv(g_text_size, 1, size);
        }

        /* rectangle in game pixels and its place in the atlas */
        float dx, dy, dw, dh, view[4], color[4];
        int c = pal[q ? l->color : 113];
        for (int k = 0; k < 3; k++)
            color[k] = ((c >> (k * 8)) & 255) / (q ? 255.0f : 216.0f);

        if (q)
        {
            float sx = (float)l->w / g->adv, sy = (q->l1 - q->l0) / (q->h1 - q->h0), more = q->smooth ? 1.0f : 0.0f;
            view[0] = ((q->high & 1) * 16 + (l->ch & 15)) * CELL + EDGE_PX - more;
            view[1] = ((q->high >> 1) * 16 + (l->ch >> 4)) * CELL + EDGE_PX - more;
            view[2] = g->w + 2 * more;
            view[3] = g->h + 2 * more;
            dx = l->x + q->shift - more * sx;
            dy = l->y + q->l0 - q->h0 * sy - more * sy;
            if (l->label)
                memcpy(color, g_label_rgb, sizeof(g_label_rgb));
            if (q->shade && l->color == 255) /* the warm white of the other numbers on the panel */
            {
                color[0] = 0.937f; color[1] = 0.929f; color[2] = 0.843f;
            }
            if (shadow)
            {
                dx += 1.0f;
                dy += 1.0f;
                color[0] = color[1] = color[2] = 0;
            }
            dw = view[2] * sx;
            dh = view[3] * sy;
            color[3] = q->shade ? 3.0f : q->smooth || (g_menu && q->high == 0) ? 2.0f : q->high == 1 ? 1.0f : 0.5f;
        }
        else
        {
            view[0] = 2;
            view[1] = LABEL_Y + 2 + l->ch * (LABEL_H * 2 + 2);
            view[2] = l->w * 2;
            view[3] = l->h * 2;
            dw = l->w;
            dh = l->h;
            dx = l->x;
            dy = l->y;
            color[3] = 0.5f;
        }

        int x0 = rnd((ox + dx * o->k) * px), x1 = rnd((ox + (dx + dw) * o->k) * px);
        int y0 = rnd((oy + dy * o->k) * py), y1 = rnd((oy + (dy + dh) * o->k) * py);
        if (x1 <= x0 || y1 <= y0)
            continue;

        glUniform4fv(g_text_view, 1, view);
        glUniform4fv(g_text_color, 1, color);
        glViewport(vx + x0, vy + vh - y1, x1 - x0, y1 - y0);
        glDrawElements(GL_TRIANGLES, 6, GL_UNSIGNED_SHORT, 0);
    }
}

static int rnd(float v) { return (int)(v < 0 ? v - 0.5f : v + 0.5f); }

static void quad(GLuint tex, float tw, float th, float scale)
{
    PROGRAM* p = g_smooth.id && scale > 1.2f ? &g_smooth : &g_sharp;
    float size[2] = { tw, th }, one[2] = { 1.0f, 1.0f };

    glUseProgram(p->id);
    glBindTexture(GL_TEXTURE_2D, tex);
    /* the smoothing filter reads whole pixels */
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, p == &g_smooth ? GL_NEAREST : GL_LINEAR);
    glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, p == &g_smooth ? GL_NEAREST : GL_LINEAR);
    glUniform2fv(p->size, 1, size);
    if (p->scale != -1)
        glUniform1f(p->scale, max(scale, 1.0f));

    if (g_v3)
    {
        glUniform2fv(p->uv, 1, one);
        glDrawElements(GL_TRIANGLES, 6, GL_UNSIGNED_SHORT, 0);
    }
    else
    {
        glBegin(GL_TRIANGLE_FAN);
        glTexCoord2f(0, 0); glVertex2f(-1, 1);
        glTexCoord2f(1, 0); glVertex2f(1, 1);
        glTexCoord2f(1, 1); glVertex2f(1, -1);
        glTexCoord2f(0, 1); glVertex2f(-1, -1);
        glEnd();
    }
}

/* vx/vy/vw/vh: main picture in OpenGL window coordinates. Returns TRUE if OpenGL state was changed. */
BOOL uis_gl_draw(const int* pal, GLuint map_tex, GLuint pal_tex, GLuint vao, int vx, int vy, int vw, int vh)
{
    g_drawn = FALSE;
    if (!g_gl_ok || !pal)
        return FALSE;

    double t0 = perf_now();

    EnterCriticalSection(&g_cs);

    if (!active())
    {
        LeaveCriticalSection(&g_cs);
        return FALSE;
    }

    float px = (float)vw / g_w, py = (float)vh / g_h;

    glActiveTexture(GL_TEXTURE0);
    upload(pal);
    perf_add(P_UPLOAD, t0);
    t0 = perf_now();

    if (g_v3)
        glBindVertexArray(vao);

    move_view();

    if (g_text && g_text_ready && (!g_atlas_sent || g_atlas_new))
    {
        glBindTexture(GL_TEXTURE_2D, g_text_tex);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_S, GL_CLAMP_TO_EDGE);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_T, GL_CLAMP_TO_EDGE);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_LINEAR);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_LINEAR);
        glTexImage2D(GL_TEXTURE_2D, 0, GL_RGBA8, ATLAS_W, ATLAS_H, 0, GL_RGBA, GL_UNSIGNED_BYTE, g_atlas);
        g_atlas_sent = TRUE;
        g_atlas_new = FALSE;
    }

    if (zoomed())
    {
        float view[4] = { g_vx, g_vy, g_w / g_zoom, g_h / g_zoom }, size[2] = { (float)g_w, (float)g_h };
        glUseProgram(g_map);
        glActiveTexture(GL_TEXTURE1);
        glBindTexture(GL_TEXTURE_2D, pal_tex);
        glActiveTexture(GL_TEXTURE0);
        glBindTexture(GL_TEXTURE_2D, map_tex);
        glUniform4fv(g_map_view, 1, view);
        glUniform2fv(g_map_size, 1, size);
        glViewport(vx, vy, vw, vh);
        glDrawElements(GL_TRIANGLES, 6, GL_UNSIGNED_SHORT, 0);
    }

    if (g_menu)
    {
        float view[4] = { 0, 0, (float)g_w, (float)g_h }, size[2] = { (float)g_w, (float)g_h };
        glUseProgram(g_pic);
        glBindTexture(GL_TEXTURE_2D, g_tex[0]);
        glUniform4fv(g_pic_view, 1, view);
        glUniform2fv(g_pic_size, 1, size);
        glViewport(vx, vy, vw, vh);
        glDrawElements(GL_TRIANGLES, 6, GL_UNSIGNED_SHORT, 0);
    }

    glEnable(GL_SCISSOR_TEST);
    glEnable(GL_BLEND);
    x_glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);

    for (int i = 0; i < g_n; i++)
    {
        const OVERLAY* o = &g_ov[i];
        float ox = o->ax * (1.0f - o->k) + o->dx, oy = o->ay * (1.0f - o->k) + o->dy;

        /* place the whole enlarged picture, let only this element through */
        int l = max(rnd((ox + o->src.left * o->k) * px), 0), r = min(rnd((ox + o->src.right * o->k) * px), vw);
        int t = max(rnd((oy + o->src.top * o->k) * py), 0), b = min(rnd((oy + o->src.bottom * o->k) * py), vh);

        if (r <= l || b <= t)
            continue;

        int zw = rnd(vw * o->k), zh = rnd(vh * o->k);
        x_glScissor(vx + l, vy + vh - b, r - l, b - t);
        glViewport(vx + rnd(ox * px), vy + vh - rnd(oy * py) - zh, zw, zh);
        quad(g_tex[0], (float)g_w, (float)g_h, o->k * min(px, py));

        if (g_atlas_sent && g_nletters)
            draw_letters(o, pal, ox, oy, vx, vy, vh, px, py);
    }

    if (g_menu && g_atlas_sent && g_nletters)
    {
        OVERLAY o = { 0 };
        SetRect(&o.src, 0, 0, g_w, g_h);
        o.k = 1.0f;
        x_glScissor(vx, vy, vw, vh);
        draw_letters(&o, pal, 0, 0, vx, vy, vh, px, py);
    }

    float ck = g_menu ? 1.0f : min(g_scale / 100.0f, 2.0f);
    int cw = rnd(CUR * 2 * ck * px), ch = rnd(CUR * 2 * ck * py);
    int cl = rnd((g_raw_x - CUR * ck) * px), ct = rnd((g_raw_y - CUR * ck) * py);
    x_glScissor(vx, vy, vw, vh);
    glViewport(vx + cl, vy + vh - ct - ch, cw, ch);
    quad(g_tex[1], CUR * 2, CUR * 2, ck * min(px, py));

    g_drawn = TRUE;
    g_drawn_seq = g_seq;
    g_drawn_x = g_raw_x;
    g_drawn_y = g_raw_y;
    g_drawn_tick = GetTickCount();
    LeaveCriticalSection(&g_cs);

    x_glDisable(GL_BLEND);
    x_glDisable(GL_SCISSOR_TEST);

    if (g_v3)
        glBindVertexArray(0);

    glBindTexture(GL_TEXTURE_2D, 0);
    glViewport(vx, vy, vw, vh);
    perf_add(P_DRAW, t0);
    return TRUE;
}
