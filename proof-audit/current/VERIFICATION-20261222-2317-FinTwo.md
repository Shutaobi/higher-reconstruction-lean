# Verification, 2026-12-22 (native two-color finite choices)

- Sec031FinTwoMultiplicity.lean source SHA-256 cdd3acc67d695cbd125fd579f8ab6f32cecde2c767d5194952c48417fb22b5c8; object SHA-256 eecfd368e02c095bf2ef5d495a17d57cbb1b1940733574eced03d4d991df7f9b.
- Lean 4.24.0, pinned donor 8819, lean -j1 -DwarningAsError=true -o, exit 0 in 14.23 seconds. Both queried declarations have only standard axioms.
- Confirms the actual finite choice multiplicities for the two square and mixed-color profiles; not the orientation, integral, or whole formality comparison.
