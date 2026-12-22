# Higher reconstruction: conditional Lean audit

This Lean project audits the logic of the 15 December 2026, 49-page revision of
*Reconstruction of hypersurface singularities from dg categories and contraction algebras*.
It does **not** claim a complete formalization. The original manuscript is not
included. See ASSUMPTIONS.md for the exact statement, model interface and scope
of each item, including geometric inputs that have not been formalized.

- `Peiffer.lean`: crossed-bimodule algebra, the normalized cocycle, change of
  linear splittings, Hochschild class, and exact zero/nonzero controls.
- `FixedPhi*.lean`: normalized algebraic cochains, transport by one specified
  algebra isomorphism, finite-free dual, unit orbits, first Postnikov data,
  zigzag and prescribed-map compatibility.
- `Spine.lean`: typed conditional chains and edge controls, distinguishing
  residue-field-supported from full categories and specified from unmarked lifts.

## Reproduce

Install Lean with Elan; `lean-toolchain` pins Lean 4.24.0.
The Lake manifest pins the dependencies. With network access for official dependencies:

    export MATHLIB_NO_CACHE_ON_UPDATE=1
    lake build
    bash scripts/verify.sh

The official mathlib olean cache may speed a clean build (the package does not ship it).
`scripts/verify.sh` audits the output of `#print axioms` for the targets declared in
the files. It checks against the standard allowlist. Explicit theorem parameters do
not appear in this output, so they must be audited separately against ASSUMPTIONS.md.
Do not use the compile output as an unconditional endorsement of the paper.

## Reading the audit

See STAGE_1.md for the external-only target and still-unproved manuscript
obligations. JET_IMAGES.md, COEFFICIENT_VANISHING.md and PEIFFER_INPUTS.md describe
new checked results and their precise input boundaries. MANUSCRIPT_FINDINGS.md
records a local source discrepancy without changing the original manuscript.


Start with V6_STATUS.md, then read V5_STATUS.md, V4_STATUS.md and
STAGE_1_V3.md for earlier progress. For the v6 reconstruction of the formal
right equivalence from compatible jets, see MOSER_INVERSE_LIMIT.md. The
finite-jet algebraic Moser argument is an alternative, not a formalization
of the original analytic ODE; its boundaries are in ALTERNATIVE_MOSER_INPUTS.md.

Verification of the first stage is not complete. The geometric and dg
identifications must still be proved for the actual objects of the paper.
The second stage (proving precisely cited external inputs) has not started.

The subsequent v7 comparisons are summarized in V7_STATUS.md. Its additional
supplementary scripts D5FamilyAudit.lean and D5FamilyTaylorAudit.lean verify
the actual (untruncated) family formulas and coefficient bounds. Run them
after the build with `lake env lean scripts/D5FamilyAudit.lean` and
`lake env lean scripts/D5FamilyTaylorAudit.lean`.

V8_STATUS.md records the new bar inverse and the chain equivalence for the
actual completed diagonal endomorphism model, together with their remaining
manuscript interfaces. See BAR_TRIANGULAR_SCOPE.md and COMPLETED_DIAGONAL_EQUIV_INPUTS.md.

V9_STATUS.md distinguishes the actual coefficient specialization, new-layer
defect test, low-degree good-truncation comparison, finite-presentation
flatness argument, and weight-16 D5 calculation from the remaining bridges.

V10_STATUS.md records the ordinary h-model endpoint comparison, the actual
tensor cone argument, and the weight-filtered part of D5 contact separation.

V11_STATUS.md records the pure Koszul augmentation, actual bar variation
and marked reconstructions, completed bar insertion, faithful finite word
substitution, and the D5 singular section / ordinary low-degree calculations.

V12_STATUS.md records the local mixed Koszul comparison, the D5 ordinary
22-jet separation on the actual family, and the current boundaries of the
bar and finite automorphism group proofs.
