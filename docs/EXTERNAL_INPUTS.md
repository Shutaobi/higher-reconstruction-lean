# External-input register — Higher Reconstruction (private checkpoint)

Reference manuscript: https://hexagonmath.org/2612.05975v1, frozen mathematical text from 2026-12-15 (49 pages). This register is an interface ledger, not a claim that every listed statement has been verified in the literature or independently formalized. A named theorem may serve as a relative input only with its exact statement and all hypotheses realized on the manuscript's actual objects. A structure field with no verified provider is NOT an external theorem merely because its name references an author.

## Trust boundary

- Lean 4.24.0, Mathlib lock f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
- Standard foundations: propext, Classical.choice, Quot.sound. Trusted evaluation and sorryAx/custom axioms must be reported separately. A clean #print axioms does not discharge quantified hypotheses or structure fields.
- External literature results: identify source, precise statement, and the specialization map; must not use stronger conclusions or incompatible hypotheses.
- Original manuscript lemmas, comparison adapters, explicit computations, and target theorems: prove in Lean, never assume as literature.
- No conditional assembly is represented as unconditional verification.

## Candidate literature inputs and original obligations

| Manuscript area | Candidate established literature inputs (reference labels as in manuscript) | Actual interface / remaining original work |
|---|---|---|
| §2.2 | Dyckerhoff §6.2, Thm 6.3; Polishchuk–Vaintrob Prop 2.3.1/4.3.1; Lowen §4.3 | Absolute (not merely relative) Hochschild differential and operations, independent periods, diagonal-to-actual complex. These manuscript adapters are original; verify non-isolated applicability. |
| §§2.3–2.5 | Lowen Prop 3.11–3.13; Takahashi Thm 6.6; Drinfeld 3.4; Chen–Wang 9.3; Stacks 090R (specific statement as used by source) | Hoch.Uniform, actual character image/bracket, unpointed original supported equivalence, twist and primitive dg-End comparison. Existing #8748/#8819/#6391 prove substantial conditional pieces; must construct remaining same-object inputs, not assume the target. |
| §3.1 | Smith Thm 3; Cattaneo–Felder Thm A.4/Prop A.5; Dolgushev–Rogers Thm 2.2; Tu §§3.4–3.5 | The actual signs, Laurent/odd Clifford adapters, marked/unmarked primitive dg comparison, weight filtration, residual gauge-to-contact path and normalization belong to original proof. DR connectedness is not a strict inverse. Existing intermediate Recovered and native two-object ObjectLH, not a blanket finished theorem. |
| §3.2 | Chevalley, finite type algebraic closure/Nullstellensatz, Noetherian stabilization and compatible inverse limits | Construct exact contact transporter cosets on original coefficients and consistent jet limits. Countable subfield embedding only, not assumed embedding all k into C. |
| Thm 2.1 reverse; §4.2 | Knörrer Thm 3.1, Takahashi 6.6, Booth Thm 6.4.6/7.1.1 | Actual dg Knörrer lift, support cut, same original nonfree MCM module and periodicity/perfect comparison. Non-isolated cases cannot use isolated-only Booth 7.2.3 indiscriminately. |
| Thm 4.3 | Homological algebra / established Ext and Hochschild comparison results as exactly applicable | Original critical layer, HH vanishing for actual finite bimodule, naturality of simple-Ext matrix/Top, one corrected f extending the whole prescribed truncation, actual bar inverse/restrictions and later lifting. Existing conditional Postnikov and LiftData constructors do not certify their producers. |
| §§5.1–5.3 | Booth 7.1.8; Iyama–Wemyss Prop 2.20, Thm 4.3, Cor 3.7(1); Stacks 0AAK | Actual intrinsic coefficient B = H^-1Q, finite-free dual residue pairing, both actions, NCCR and all original geometric inputs, specified φ criterion. DualFrame and fixedPhi_from_tower/duality are meaningful conditional proofs. |
| §§6–7, Thm 7.5 / Cor 7.8 | Brown–Wemyss single-curve classification, Keller–Yang Lemma 2.9, Van den Bergh model comparison, Chevalley/Nullstellensatz | Original geometry on same f and generator, common homogeneous-kernel minimal presentation, ordinary versus completed dg comparison, Jacobi recognition, correct unmarked conclusion. Literal common recognition has an actual checked conditional zigzag. |
| Thm 8.1 | Named geometric/McKay/Booth ingredients only as exact applicable results | Must realize for each c the actual regular crepant contraction, marked ordinary and graded algebra, full odd product and Q period comparison. D5 22-jet unmarked separation itself is not an assumed input; it has actual standard-only proof evidence and source replay. |

## Verification state

The independent audit dated 2026-12-22 provides theorem-by-theorem source locations, imported artifact hashes and current-source checks. No whole-paper Phase 1 acceptance or clean all-module reproduction is asserted. Consult the audit alongside source manifests and actual build receipts. Keep this register updated with precisely cited verified suppliers and flag unimplemented original steps as such. Do not introduce new axioms, sorry/admit, or weaken the original statements to obtain a green build.

