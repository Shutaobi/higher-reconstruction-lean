# Verification, 2026-12-23 (four original-chain bridges)

Lean 4.24.0, pinned original banks and verified direct imports. Four strict -j1 -DwarningAsError=true -o builds exit 0; 13 explicitly queried declarations have only standard axioms.

| Module | Source SHA-256 | Object SHA-256 | Seconds |
|---|---|---|---:|
| Sec043OriginalFixedRelative |911ad680a21f73a11b1739ed104645761c27788e2c97b66e36a74b781772b755|ba6e0cb0cc7fc5d0a75e0e0dc1eec30425625fa35a522559d7b701085ea72a1e|14.55|
| Sec081D5LiteralFreeCorner |5065f8799f042d4fea1a770d82922fe6804fe150a06d4c7b3630bbda19da9ac5|feea73a0ec68000da67d34deb574204d9a040347a1c991ef3cf2d7ff8b287cc9|13.47|
| Sec025NativeSameRosterUnaryBinary |1b23e4e19a308ec325eccdd288a4783f8f67f34734cfc47d6d18a2d7d0c4a532|e4383b12db7b9ab1b6a35a7f2ba7acd7c004fe95f8dd0afc84751f74a1505a5d|7.88|
| Sec075OriginalMarkedArrow |459910bb284532c9ddd64c9c1959e7ae6ee21e1158d54517fd38d31112126265|410dc0bf5a5fd186a0524818c76f023e8536745d71f374fcbdbe7ca73b95df8d|5.40|

Results: original canonical Good0 model supplies coordinates and real relative Postnikov under the specified original inputs; original D5 mesh relations produce a literal source free-corner quotient map; original HH unary and binary slot reads agree for the same word roster; original pre-deletion marked weak arrow is transported using its actual homogeneous comparison. These do not assert the missing geometric model identifications, full HH class comparison, or full verification of theorems with unresolved inputs.
