# Verification, 2026-12-22 (five original-chain modules)

Lean 4.24.0; exact original donor banks; strict -j1 -DwarningAsError=true -o. All five actual runs exit 0 and 25 specifically queried declarations use only standard axioms.

| Module | Source SHA-256 | Object SHA-256 | Seconds |
|---|---|---|---:|
| Sec025NativeHomotopyInnerSlots | e9b3ebb17bcc1955d10832c7c504d37239e46f69c845ad8e8481afe682456ae1 | e718f3738e8407a431d2fe74cb829922d3a47e72b557f077997483334cac3976 | 14.47 |
| Sec081OriginalFreePaths | 97597ef2a1d2134615669de5246116addd314f8ab12fc1c24f9c029d302085d7 | 23714817b33da3defc7d4a9e3d6e34539410baa0605fe1778b164ec4900fdb44 | 4.79 |
| Sec051NativeCOSMixedBase | 3687fc1d4544701ad434a5e5f3193783d08e0673f7bbf0ad595a81ffe5a645cc | 3b088d2def86da3cd4ca645e5d6eba0b83b429f77669d49f36f74b7e0f5708dd | 13.44 |
| Sec021MarkedNativeCone | 73367c26a1827a1933e7d3d2e5ef65093621c7b090b4fadbd2d74e7bd97f1620 | edb68b07afaa4218ca7f74119f086bb9022962abd081e14aeb038425b74b2238 | 3.99 |
| Sec031NativeSum9Single | 1d1e35824249e935491c3a01337beec1ceb1ff76788eb0685c0f557ce1e0093d | 6edb72226f5cc8b6e6c203ee649ff2e36d50d60fe9dce5b181c661357f07cd70 | 14.48 |

The verified results give actual unary/binary homotopy slots, original marked free-corner path reads, original COS mixed quotient actions, original marked cone comparison/inverses for matching first arrow, and the exact sum9 reduction to its unique original all-ground index for the square profiles. The remaining full-word comparison, same-geometry/Ext transport, exact stable triangle comparison, and concrete integral/evaluation still need proof. No whole-paper acceptance is asserted.
