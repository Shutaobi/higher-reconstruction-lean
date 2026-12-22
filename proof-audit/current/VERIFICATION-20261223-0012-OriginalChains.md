# Verification, 2026-12-23 (four original-chain modules)

Lean 4.24.0, strict -j1 -DwarningAsError=true -o; original pinned objects and verified direct imports, all four exit 0. Fourteen queried declarations have only standard axioms.

| Module | Source SHA-256 | Object SHA-256 | Seconds |
|---|---|---|---:|
| Sec051OriginalFullStableCoefficient | 454b155ff6237d6a1002f2c69a9e52cfcbb14f744d64ddab6725b91c261b9bb7 | 0abbddb3f2e076806199f1556302ddfe9bcfba7c25a5a25996e1e230f5736c3b |35.70|
| Sec043OriginalGood0Ingress |64ad1a9b9083765a244c9c9bfa8277483db94ce9eb799aca30f181d3622d1f6a|8c3c3dc4d5bd1514e6671b182b8b723c3104cfd300c7ad1ec7b37caf25906162|2.88|
| Sec025NativeAllBRead |a753db52461b1c8d707ffb386b7864b5a402927cdb46a59f0dcf02c3532c7ff5|bc13bc8d559821ae39c65aa5c6fae7a061b05c35d5b53c915b26c6be52b84227|9.60|
| Sec031NativeFlagSwap |4adaf2aa331b6ffeff62ac5fccb9fe2b570cfa723f78690aefc265d55c421bf5|302ca4f6932603eb35bd815e3f112ba0fc02229232bdcb5f658015bd9f59cd11|23.02|

These prove original full H^-1 to the stable Hom quotient along a given finite-free cover, original Good0 augmentation and marked ingress, all-word original native b roster read, and actual flag-arrival swap/chart relabeling. They do not assert the remaining geometric coefficient and bimodule comparisons, selected strict minimal-model transport, whole HH class equality, or concrete CF integral identity.
