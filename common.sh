# shared by Install.command and Uninstall.command (works with the bash 3.2 of macOS)

EXE_ORIGINAL=b4eea67400bf608d26a610539caf582078b750b0fd51c9c02450a08fcaadf4f1
BACKUP=retina_patch_backup

say()  { printf '%s\n' "$*"; }
finish() {
    say ""
    if [ -t 0 ] && [ -z "$NO_WAIT" ]; then printf 'Press Return to close.'; read -r _; fi
    exit "$1"
}
stop() { say ""; say "STOPPED: $*"; finish 1; }

sha() { shasum -a 256 "$1" | cut -d ' ' -f 1; }

# Programs of the game: below the folder given, or in all the usual places
find_games() {
    if [ -n "$1" ]; then
        find "$1" -maxdepth 12 -iname dmcr.exe -not -path '*/_to_delete/*' 2>/dev/null
        return
    fi
    for place in "$HOME/Applications" /Applications "$HOME/Library/Application Support/CrossOver/Bottles"; do
        [ -d "$place" ] && find "$place" -maxdepth 12 -iname dmcr.exe -not -path '*/_to_delete/*' 2>/dev/null
    done | sort -u
}

# Sets GAME to the folder of the game
choose_game() {
    list=$(find_games "$1")
    count=$(printf '%s\n' "$list" | grep -c .)
    if [ "$count" -eq 0 ]; then
        say "I could not find the game (dmcr.exe)."
        say "Install Cossacks: Back to War with Porting Kit first. If it is somewhere else,"
        say "drag the application or its folder onto this window and press Return:"
        read -r dragged || dragged=
        # the Terminal ends a dragged path with a space, "read" has taken the backslashes out already if there were any
        dragged=$(printf '%s' "$dragged" | sed -e 's/^ *//' -e 's/ *$//' -e "s/^'\(.*\)'\$/\1/" -e 's/\\\(.\)/\1/g')
        [ -n "$dragged" ] || stop "no game was chosen."
        list=$(find_games "$dragged")
        count=$(printf '%s\n' "$list" | grep -c .)
        [ "$count" -gt 0 ] || stop "there is no dmcr.exe in $dragged"
    fi
    if [ "$count" -gt 1 ]; then
        say "I have found more than one game:"
        printf '%s\n' "$list" | awk '{ printf "  %d) %s\n", NR, $0 }'
        printf 'Which one (number)? '
        read -r number || number=
        case $number in ''|*[!0-9]*) stop "no game was chosen." ;; esac
        list=$(printf '%s\n' "$list" | sed -n "${number}p")
        [ -n "$list" ] || stop "there is no such number."
    fi
    GAME=$(dirname "$list")
}

not_running() {
    if pgrep -i -f 'dmcr\.exe' >/dev/null 2>&1; then
        stop "the game is running. Close it and start this again. Nothing was changed."
    fi
}
