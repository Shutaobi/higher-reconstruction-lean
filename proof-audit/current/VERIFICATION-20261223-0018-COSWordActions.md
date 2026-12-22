# Verification, 2026-12-23 (original mixed full-word actions)

Lean 4.24.0, pinned baseline and verified direct module imports. All three strict -j1 -DwarningAsError=true -o builds exit zero, eight printed declarations depend only on standard axioms.

| Module | Source SHA-256 | Object SHA-256 | Seconds |
|---|---|---|---:|
| Sec051NativeCOSToWindows |60bc6b76e0fc0e7c2bdbed0130c7124bcd6c614f95c48aa064f0e792265af7ab|bd0beca8b00c32603561c726ade8914a14dd89a0f6a9da0c9c72c169bd95b360|1.54|
| Sec051NativeCOSWordMarks |e4daa7f68f8b0fb544948f90f5d278ccb613b3ac884ff2fb1da7ef009561e4ec|bc61378151d83ce425f9656e8a2e58ac665ca32861f7c7b03452313372c0d5dc|8.75|
| Sec051NativeCOSWordActions |174b97d6558b95f060a19bb5113ebe18bca848128733a09a49129da55a8ca8a5|94016a600613dc749d5ec76029ad7ac34b37ec863896242e462e71a9ab70c645|23.36|

This verifies the original full cohomology class left/right actions, the original marked-word coordinate and surjectivity, and both actual fullMarkedLeft/Right_all equations. The original IW/Ext comparison and compatible cross-ring coefficient still need to be assembled.
