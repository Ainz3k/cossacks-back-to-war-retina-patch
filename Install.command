#!/bin/bash
# Installs the Retina Patch for Cossacks: Back to War.
# It puts two files into the folder of the game and keeps the previous ones. The program of the game is not changed.
#   Install.command [application or folder of the game]

HERE=$(cd "$(dirname "$0")" && pwd) || exit 1
. "$HERE/common.sh"

say "Cossacks: Back to War - Retina Patch (HD) for Mac (M1+)"
say ""

[ -f "$HERE/patch/mdraw.dll" ] && [ -f "$HERE/patch/ddraw.ini" ] || stop "the folder \"patch\" is missing. Unpack the whole archive first."

choose_game "$1"
say "Game: $GAME"
not_running

EXE=$(find "$GAME" -maxdepth 1 -iname dmcr.exe | head -n 1)
if [ "$(sha "$EXE")" != "$EXE_ORIGINAL" ]; then
    say ""
    say "This is not the GOG version 1.35 the patch was made for, or its dmcr.exe was changed."
    say "If the patch does not know the program, the game runs without the new features."
    printf 'Install anyway? (y/N) '
    read -r answer || answer=
    case $answer in y|Y|yes) ;; *) stop "unknown version of the game. Nothing was changed." ;; esac
fi

SAVE="$GAME/$BACKUP"
FIRST=
if [ ! -d "$SAVE" ]; then
    FIRST=yes
    mkdir "$SAVE" || stop "I can not write to the folder of the game. Nothing was changed."
    for f in mdraw.dll ddraw.ini mode.dat; do
        if [ -f "$GAME/$f" ]; then cp -p "$GAME/$f" "$SAVE/$f" || stop "the backup failed. Nothing was changed."; fi
    done
    say "Backup of the previous files: $BACKUP"
else
    say "The backup from the first installation is kept."
fi

cp "$HERE/patch/mdraw.dll" "$GAME/mdraw.dll" || stop "mdraw.dll could not be copied."
if [ -f "$GAME/ddraw.ini" ] && grep -q '^ui_scale=' "$GAME/ddraw.ini"; then
    say "Your settings from the last version are kept."
else
    cp "$HERE/patch/ddraw.ini" "$GAME/ddraw.ini" || stop "ddraw.ini could not be copied."
fi
xattr -d com.apple.quarantine "$GAME/mdraw.dll" "$GAME/ddraw.ini" 2>/dev/null

# First installation: the real resolution of the main screen, the game keeps it at the beginning of mode.dat
size=$(system_profiler SPDisplaysDataType 2>/dev/null | awk '
    /Resolution:/ { for (i = 2; i < NF; i++) if ($i == "x") size = $(i - 1) " " $(i + 1); if (first == "") first = size }
    /Main Display: Yes/ { main = size }
    END { print (main != "" ? main : first) }')
width=${size%% *}
height=${size##* }
case "$width$height" in ''|*[!0-9]*) width=0 ;; esac
if [ "$width" -gt 3840 ]; then width=$((width / 2)); height=$((height / 2)); fi
if [ -n "$FIRST" ] && [ "$width" -ge 1280 ]; then
    rest=$(sed 's/^ *[0-9][0-9]* *[0-9][0-9]*//' "$GAME/mode.dat" 2>/dev/null)
    printf '%s %s%s' "$width" "$height" "${rest:- 63 0 0 99 8 6 1 2}" > "$GAME/mode.dat"
    say "Resolution: ${width}x${height}"
fi

# Wine: draw in real pixels and scroll smoothly
REG="${GAME%%/drive_c/*}/user.reg"
if [ -f "$REG" ]; then
    [ -f "$SAVE/user.reg" ] || cp -p "$REG" "$SAVE/user.reg"
    perl -0777 -pi -e '
        my $head = "[Software\\\\Wine\\\\Mac Driver]";
        $_ .= "\n$head\n" if index($_, $head) < 0;
        for my $k ("RetinaMode", "UsePreciseScrolling") {
            s/(\Q$head\E[^\n]*\n(?:(?!\[)[^\n]*\n)*?)"$k"="[^"\n]*"/$1"$k"="y"/
                or s/(\Q$head\E[^\n]*\n(?:#[^\n]*\n)*)/$1"$k"="y"\n/;
        }' "$REG" || say "Note: Wine could not be set up, start the game twice instead."
fi

say ""
say "Done. Start the game as usual."
say "To remove the patch, run Uninstall.command."
finish 0
