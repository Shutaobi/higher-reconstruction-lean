import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeRawUnitRead21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawOrderedPairDifferential21

/-! The original differential of a one-unit padded crossed word gives
the genuine local absorption defect. At a marked singleton itself it
gives idempotence, not equality with the global unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)
variable {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)

theorem rawCobOneBlockLinear_letter_single21 {J : ℤ → Type} (a : Sigma J) (r : K) :
    bareCobOneBlockLinear21 K (letter (Finsupp.single a r)) = r • bareCobOneBlock21 K [a] := by
  rw [letter_single, map_smul, bareCobOneBlockLinear_word21]

private theorem rawUnitMinusSign21 (K : Type) [Field K] :
    koszulSign K (-1) = (-1 : K) := by
  rw [koszulSign, if_neg (by decide)]

include st in
theorem relativeRawUnit_leftBoundary21 (a : S.labels.Label) :
    let u := relativeRawUnitLetter21 S (S.matrixIncidence.source a)
    let x := relativeRawLabelEquiv21 S a
    rawCobDifferential21 (relativeRawOps21 S m) (bareCobOneBlock21 K [u,x]) =
      bareCobOneBlock21 K [u] * bareCobOneBlock21 K [x] - bareCobOneBlock21 K [x] := by
  dsimp only
  rw [rawCobOrderedPairDifferential21 _ _ _
    (relativeRawOps_unary21 S st _) (relativeRawOps_unary21 S st _)]
  rw [relativeRawOps_leftUnit21 S st a, rawCobOneBlockLinear_letter_single21,
    relativeRawUnit_degree21 S st, rawUnitMinusSign21, neg_one_smul, neg_one_smul]
  abel

include st in
theorem relativeRawUnit_rightBoundary21 (a : S.labels.Label) :
    let x := relativeRawLabelEquiv21 S a
    let u := relativeRawUnitLetter21 S (S.matrixIncidence.target a)
    rawCobDifferential21 (relativeRawOps21 S m) (bareCobOneBlock21 K [x,u]) =
      koszulSign K (S.labels.degree a) •
        (bareCobOneBlock21 K [x] - bareCobOneBlock21 K [x] * bareCobOneBlock21 K [u]) := by
  dsimp only
  rw [rawCobOrderedPairDifferential21 _ _ _
    (relativeRawOps_unary21 S st _) (relativeRawOps_unary21 S st _)]
  rw [relativeRawOps_rightUnit21 S st a, rawCobOneBlockLinear_letter_single21,
    relativeRawLabelEquiv_degree21 S a, smul_sub]

include st in
theorem relativeRawUnit_idempotenceBoundary21 (i : Slot.{0}) :
    let u := relativeRawUnitLetter21 S i
    rawCobDifferential21 (relativeRawOps21 S m) (bareCobOneBlock21 K [u,u]) =
      bareCobOneBlock21 K [u] * bareCobOneBlock21 K [u] - bareCobOneBlock21 K [u] := by
  have h := relativeRawUnit_leftBoundary21 S st (S.unitLabel i)
  dsimp only at h
  rw [st.unit_src i] at h
  exact h

#print axioms rawCobOneBlockLinear_letter_single21
#print axioms relativeRawUnit_leftBoundary21
#print axioms relativeRawUnit_rightBoundary21
#print axioms relativeRawUnit_idempotenceBoundary21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
