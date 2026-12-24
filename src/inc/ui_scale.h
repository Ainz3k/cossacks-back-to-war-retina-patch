#ifndef UI_SCALE_H
#define UI_SCALE_H

#include <windows.h>
#include "opengl_utils.h"

/* Enlarges the interface of Cossacks: Back to War (GOG 1.35) without enlarging the map */
void uis_init();
void uis_cycle();
void uis_map_mouse(UINT msg, WPARAM wParam, int* x, int* y);
void uis_gl_create(BOOL version3, BOOL core_profile);
const BYTE* uis_lock_base(BOOL* changed);
BOOL uis_is_plain();
BOOL uis_is_idle();
void uis_unlock_base();
BOOL uis_wheel(int delta);
void uis_key_down(WPARAM key, LPARAM info);
BOOL uis_gl_draw(const int* pal, GLuint map_tex, GLuint pal_tex, GLuint vao, int vx, int vy, int vw, int vh);

#endif
