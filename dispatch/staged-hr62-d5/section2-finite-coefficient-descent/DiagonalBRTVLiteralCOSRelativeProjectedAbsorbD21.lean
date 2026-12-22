import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedBlock21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawSingletonCycle21

/-! The raw derivation has the correct degree-zero vertex behavior. For
each absorption generator the remaining condition is *exactly* that
the projected derivative of its original block has the same endpoint.
No endpoint preservation of arbitrary derivatives is assumed here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)
variable {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)

include st in
theorem relativeRawUnit_wordDegree21 (i : Slot.{0}) :
    degree (susp (relativeRawDegreeIndex21 S)) [relativeRawUnitLetter21 S i] + 1 = 0 := by
  simp [degree, relativeRawUnit_degree21 S st i]

include st in
theorem relativeRawParity_unit21 (i : Slot.{0}) :
    rawCobParity21 K (relativeRawDegreeIndex21 S) (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) =
      bareCobOneBlock21 K [relativeRawUnitLetter21 S i] := by
  have hs := congrArg (koszulSign K) (relativeRawUnit_wordDegree21 S st i)
  have hz : koszulSign K 0 = 1 := rfl
  rw [bareCobOneBlock21, dif_neg (List.cons_ne_nil _ _), rawCobParity_block21, hs, hz, one_smul]

include st in
theorem relativeRawDifferential_unit21 (i : Slot.{0}) :
    rawCobDifferential21 (relativeRawOps21 S m) (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) = 0 :=
  rawCobDifferential_singleton_ofUnary21 _ _ (relativeRawOps_unary21 S st _)

include st in
theorem relativeRawDifferential_unitsMul21 (i j : Slot.{0}) :
    rawCobDifferential21 (relativeRawOps21 S m)
      (bareCobOneBlock21 K [relativeRawUnitLetter21 S i] *
        bareCobOneBlock21 K [relativeRawUnitLetter21 S j]) = 0 := by
  simp only [rawCobDifferential_leibniz21, relativeRawDifferential_unit21 S st i,
    relativeRawDifferential_unit21 S st j, zero_mul, mul_zero, add_zero]

include st in
theorem relativeProjected_dLeftAbsorb_compare21 (i : Slot.{0})
    (w : List (Sigma (relativeRawDegreeIndex21 S))) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      (bareCobOneBlock21 K [relativeRawUnitLetter21 S i] * bareCobOneBlock21 K w)) =
        relativeProjectedVertex21 S K i *
          relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
            (bareCobOneBlock21 K w)) := by
  unfold relativeProjectedVertex21 relativeProjectedJ21
  rw [rawCobDifferential_leibniz21, relativeRawDifferential_unit21 S st i,
    zero_mul, zero_add, relativeRawParity_unit21 S st i, map_mul]

include st in
theorem relativeProjected_dRightAbsorb_compare21 (j : Slot.{0})
    (w : List (Sigma (relativeRawDegreeIndex21 S))) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
      (bareCobOneBlock21 K w * bareCobOneBlock21 K [relativeRawUnitLetter21 S j])) =
        relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
          (bareCobOneBlock21 K w)) * relativeProjectedVertex21 S K j := by
  unfold relativeProjectedVertex21 relativeProjectedJ21
  rw [rawCobDifferential_leibniz21, relativeRawDifferential_unit21 S st j,
    mul_zero, add_zero, map_mul]

#print axioms relativeRawUnit_wordDegree21
#print axioms relativeRawParity_unit21
#print axioms relativeRawDifferential_unit21
#print axioms relativeRawDifferential_unitsMul21
#print axioms relativeProjected_dLeftAbsorb_compare21
#print axioms relativeProjected_dRightAbsorb_compare21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
