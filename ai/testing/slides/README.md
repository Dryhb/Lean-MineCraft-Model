# UM slides (project video deck)

`ai/testing/start_slides.sh [deck.json]` opens the editor. `start_slides.sh deck.json --present [N]` presents fullscreen from slide N
(`--auto` = auto-run). `start_slides.sh deck.json --present N --record [OUT.mp4] [--audio SOURCE]` = hands-free video: auto-runs
from slide N to the end while recording, then quits (default file: `recordings/<deck>_<time>.mp4` next to the deck).
Needs the test bench venv (PySide6, matplotlib) plus `pygments` (code colours). The 3D view needs `render3d/` set up
(`render3d/fetch_assets.py`), exactly like the test bench. `example.json` exercises every item type.

## Editor
- Left: slides (drag to reorder; Slide menu: new Ctrl+M, duplicate, delete, move, PgUp/PgDn). Centre: 1920×1080 canvas.
  Right: properties of the selected item (or the slide background).
- Insert (toolbar, Insert menu, right click): text (Markdown: `# title`, `**bold**`, `- bullets`), rectangle, ellipse, line, arrow,
  Java / Lean / C / Python code, code from a file, image, LaTeX, 3D view (a case's `trace.json` or a `.litematic`).
- Code from a file (also `Pick lines from file...` on a code item, which reopens the file of its ref with its lines selected):
  the file is shown; click / drag selects lines, Shift+click extends, Ctrl+click adds or removes; find (Enter = next), go to line,
  `Other file...`. Header = file name, ref = `repo/path:30,34-36`, line numbers = the file's. A gap between picked runs becomes
  one `// ...` (`--`, `#`) line. Nothing picked = the whole file.
  You can also drop files on the canvas: an image becomes an image item, `.java/.lean/.c/.py` a code item, `.json/.litematic` a 3D view.
- Mouse: drag to move, rubber band to select several, blue square to resize (lines: end point; Shift = keep aspect / snap angle by 45°).
  Arrows nudge 1 px (Shift: 10). Del deletes. Ctrl+C/V/D, Ctrl+Z/Ctrl+Shift+Z, Ctrl+] / Ctrl+[ = front / back.
- Code: `theme` = `deck` (default: the deck's colours for that language) or a fixed pygments style; `fit` shrinks the code
  to the box; header bar shown when `header` or `ref` is set.
- Code colours (Edit > Code colours..., or the button on a code item): per language a base style, background and a colour per
  token category (text, name, keyword, type, function, builtin, decorator, string, number, comment, preprocessor, operator,
  punctuation; reset = back to the base style), live preview, copy to all languages, use as default for new decks. Saved in the deck.
  `focus` = line groups for a walkthrough, e.g. `34-36; 30; ` : after the item appears, each Right press highlights the next
  group and dims the other lines (empty last group = all lines normal again). Numbers as shown by linenos.
- LaTeX: math (wrapped in `$…$`). `usetex` = real LaTeX (amsmath; `aligned`, etc.), else matplotlib mathtext.
- `step`: the item appears at that Right-arrow press in the presenter (0 = with the slide): builds within a slide.
- 3D view: `tick` = start tick, `autoplay`/`tps`, `controls` = none | ticks (tick/action buttons, play, timeline) | full (whole viewer toolbar), drawn on top of the box, `overlay` = its text overlay,
  `fast` = untextured. In the editor it is a placeholder. `Preview in a window` opens the viewer at that tick: orbit / zoom there,
  then `Use preview camera` saves the camera (and Follow machine) for the presenter; `Clear camera` = automatic framing again.
- Zoom: Edit/Insert > `Zoom on selection` (Ctrl+Alt+Z) puts an invisible zoom area (orange dashed in the editor) around the
  selected items, at the step after the slide's last one. From its `step` the presenter glides onto that area (16:9 around it,
  kept inside the slide); `dur` = presses until it glides back out (0 = stays zoomed to the end of the slide). Insert > `Zoom area` = by hand.
- Slide properties (click the empty canvas): background, `auto (s)` = auto-run seconds per step (`4`, or `3, 6, 2` per step, the
  last repeats), `transition` (fade or none, into the slide and between its steps),
  `notes` (Markdown voiceover script for the presenter notes window).

## Presenter (F5 current slide, Shift+F5 from start)
Right / Space / PgDn / Enter = next step or slide, Left / PgUp / Backspace = back, Home / End, F or F11 = fullscreen, Esc = close.
Pen: D = pen, H = highlighter (pressing it again = off; the mouse then draws instead of moving 3D views), 1-5 = colour
(red, yellow, green, blue, white), Ctrl+Z = undo a stroke, C = clear; drawings clear at the next step.
A = auto-run on / off. F9 = record the presenter window to MP4 (again = stop; `recordings/` next to the deck), Shift+F9 = with
the audio source chosen in the editor (Present > Recording audio source...; pick a microphone, not a `.monitor`). Recording grabs
the screen area of the window: keep it unobstructed (notes window on another screen). The cursor is not recorded; pen and laser are.
N = notes window (separate window, for a second screen: slide / step, elapsed time (T resets), notes, preview of the next view;
the keys work there too, Esc hides it). L = laser pointer (red dot, also over 3D views). The cursor hides after 2 s without moving.
The first 3D view of the slide: Up / Down = tick ±1, Shift+Up / Down = action ±1, P = play / pause, R = back to its start (tick, camera).
The mouse orbits (left drag), pans (right drag) and zooms (wheel) the 3D view live. A 3D view restarts at its tick each time it appears.

## File
JSON, saved atomically. Image and 3D paths are relative to the deck file. Code is stored **inline** in the deck: a deck
with excerpts of the decompiled Minecraft source (`ai/src`) must not be committed (see the root `.gitignore` rules).
