# Strict continuations, batch 1423

The two source modules below passed both the stdin probe and the named Lean kernel check. All eleven explicitly queried declarations have only standard Lean axioms (propext, Classical.choice, Quot.sound).

- Sec081ActualComputedKarProjectionSameWireTarget: seven declarations, including the computed literal marked Cartan projection through the actual signed wire equivalence and the scalar-coordinate read.
- Sec081ActualComputedWeylMarkingReduction: four declarations, including the finite native Weyl reduction and the residual diagram marking certificate.

The batch as a whole returned nonzero: the same-U source adapter did not pass, and both final original §8 endpoints were consequently skipped. These are not claimed complete. No failed or skipped source, compiler object, cache, or private log is included in this commit. The final selected-graph observer and a clean source replay remain required.
