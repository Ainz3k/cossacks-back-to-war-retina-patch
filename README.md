# Cossacks: Back to War – Retina Patch (HD) for Mac (M1+)

Play **Cossacks: Back to War** (GOG version 1.35) on an Apple Silicon Mac in the full resolution of the screen, with an interface you can actually read.

> **This is a beta, and your feedback decides what comes next.** Tell me how it runs on your Mac – and please say so if something does not work: open an [issue](../../issues) with your Mac model, macOS version, screen resolution and, if you can, a screenshot. "Works fine on my M2" helps as well.
>
> Tested on: MacBook Air M3, 8 GB / 512 GB, macOS 27.2.1 (26B131).

![The game at 2880x1864](docs/game.jpg)

## What it does

- **No more black screen.** Fixes the freeze that stops the game on Apple Silicon.
- **Full resolution**, up to the real pixels of a Retina screen. Units, trees and ground are drawn down to the bottom edge.
- **Interface scaling** from 100 to 200 %: panels, minimap, resource bar, menus, messages. The map stays sharp, only the interface grows. Choose it in *Options → Interface Scale* or with **Fn+F10** while playing.
- **Sharp text** in the game and in the menus, no grain in the menu pictures.
- **Zoom** with two fingers on the trackpad or with the mouse wheel.
- **Room for the notch**: the resource bar splits and leaves the camera free.
- **Escape** opens and closes the drop-down menu.

![Options in the game](docs/options.jpg)

## What you need

- A Mac with Apple Silicon (M1 or newer)
- Your own copy of the game from [GOG](https://www.gog.com), version 1.35
- The game installed with [Porting Kit](https://www.portingkit.com)

**The patch contains no files of the game.**

## Installation

1. Quit the game.
2. Download the zip file from *Releases* and unpack it.
3. Open **Terminal**, type `bash` and a space, drag **Install.command** onto the window and press Return.
4. If macOS asks whether Terminal may change other apps, allow it.
5. Start the game as usual.

The installer looks for the game, checks its version, keeps a copy of the files it replaces and sets the resolution. If you double-click the file instead, macOS will probably refuse to open it, because it is not signed by a registered developer. It is a plain text file, you can read what it does.

**By hand:** copy `mdraw.dll` and `ddraw.ini` from the folder `patch` next to `dmcr.exe` and start the game twice.

**Removal:** run **Uninstall.command** the same way. The previous files come back.

## Settings

In `ddraw.ini` next to the game, section `[DMCR]`:

| Setting | Meaning |
| --- | --- |
| `ui_scale` | size of the interface in percent, `0` = automatic |
| `notch_width` | width of the notch on a screen 2880 pixels wide, `-1` = automatic, `0` = none |
| `zoom_max` | closest view in percent |

## Known limits

- Only `dmcr.exe` of the GOG version 1.35 is supported. The patch recognises it and does nothing in other versions.
- Scaling, sharp text and zoom in the game need a resolution at least 1280 pixels wide.
- Labels that are painted on the menu pictures ("Single Player", "Apply") are smoothed, not redrawn.
- Multiplayer, Intel Macs and Windows are untested. If you try them, let me know how it went.

## How it works

The game draws through `mdraw.dll`. This patch replaces it with a modified build of [cnc-ddraw](https://github.com/FunkyFr3sh/cnc-ddraw) that knows this one game: it separates the interface from the map while the game draws, enlarges it on the graphics chip and prints the text with the large fonts the game already has. The freeze came from an old processor instruction (`jcxz`) that Rosetta 2 handles wrong; it is corrected in memory while the game starts, `dmcr.exe` on the disk is not touched.

The code of the patch is in [`src/src/ui_scale.c`](src/src/ui_scale.c). To build it you need mingw-w64:

```
cd src
make TARGET=mdraw.dll
```

## Credits

- [cnc-ddraw](https://github.com/FunkyFr3sh/cnc-ddraw) by FunkyFr3sh and contributors (MIT licence)
- Made by [Ainz3k](https://github.com/Ainz3k).

This is a fan project. It is not connected with GSC Game World or GOG. *Cossacks* is a trademark of its owner.

Licence: [MIT](LICENSE)
