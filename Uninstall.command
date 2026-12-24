#!/bin/bash
# Takes the Retina Patch out of Cossacks: Back to War and puts the previous files back.
# Nothing is deleted: the files of the patch are moved to a folder next to the game's files.
#   Uninstall.command [application or folder of the game]

HERE=$(cd "$(dirname "$0")" && pwd) || exit 1
. "$HERE/common.sh"

say "Removing the Retina Patch from Cossacks: Back to War"
say ""

choose_game "$1"
say "Game: $GAME"
not_running

SAVE="$GAME/$BACKUP"
[ -f "$SAVE/mdraw.dll" ] || stop "there is no backup ($BACKUP), so the patch was not installed with Install.command. Nothing was changed."

OLD="$GAME/retina_patch_removed_$(date +%Y%m%d%H%M%S)"
mkdir "$OLD" || stop "I can not write to the folder of the game. Nothing was changed."
for f in mdraw.dll ddraw.ini mode.dat; do
    if [ -f "$GAME/$f" ]; then mv "$GAME/$f" "$OLD/$f" || stop "$f could not be moved."; fi
    if [ -f "$SAVE/$f" ]; then cp -p "$SAVE/$f" "$GAME/$f" || stop "$f could not be put back."; fi
done

# Wine: only the two settings go back, everything else may have changed since
REG="${GAME%%/drive_c/*}/user.reg"
if [ -f "$SAVE/user.reg" ] && [ -f "$REG" ]; then
    for k in RetinaMode UsePreciseScrolling; do
        before=$(grep "^\"$k\"=" "$SAVE/user.reg" | head -n 1)
        LINE=$before KEY=$k perl -ni -e 'if (/^"\Q$ENV{KEY}\E"=/) { print "$ENV{LINE}\n" if $ENV{LINE} ne "" } else { print }' "$REG"
    done
fi
mv "$SAVE" "$OLD/backup"

say ""
say "Done. The files from before the patch are back."
say "The files of the patch are in $(basename "$OLD"), you can delete that folder."
finish 0
