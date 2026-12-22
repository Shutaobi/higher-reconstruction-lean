import HigherReconstruction.DiagonalBRTVOriginalTableRawSumDifferential31
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! This is exactly the original signed literal matrix differential
read in the appropriate summand. It does not declare a distinguished
triangle predicate or arbitrary alternative graded Hom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita FormalDiagonalHessian
universe u
variable {k I : Type u} [Field k] {F : P k I}
private abbrev exactRawSumLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => exactRawSumLiteralTable31 F
local notation "φ" => algebraMap k (P k I)

theorem actualLiteralRawSumD_entry31 {A B : Z2.Label F} (n : ℤ) (x : ((ℒ).hom A B).X n) :
    Z2.raw φ (actualTableRawSumRead31 (ℒ) A B (n+1)
      (actualTableRawSumD31 (ℒ) A B (actualTableRawSumIn31 (ℒ) A B n x))) =
        B.down.D * Z2.raw φ x - DiagonalWeights.twist n (Z2.raw φ x * A.down.D) := by
  rw [actualTableRawSumD_at31,actualTableRawSum_read_same31,Z2.entry_d]

#print axioms actualLiteralRawSumD_entry31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
