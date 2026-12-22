import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedAbsorbD21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalOrderedCornerProject21

/-! The actual projected raw differential commutes with the original
ordered corner projection on a raw local-unit sandwich. The left
unit is parity even and both units are raw cycles. No quotient
differential, grading declaration, or dg claim is needed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k K : Type} [Field k] [Field K] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeProjectedRawD_sandwich_originalProject21 {m : Ops K S.labels.Label}
    (st : Objectwise S.matrixIncidence S.labels.degree S.unitLabel m)
    (i j : Slot.{0}) (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m)
        (bareCobOneBlock21 K [relativeRawUnitLetter21 S i] * x *
          bareCobOneBlock21 K [relativeRawUnitLetter21 S j])) =
      relativeNormalOrderedCornerProject21 S K i j
        (relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) x)) := by
  change _ = relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S i]) *
    relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) x) *
    relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S j])
  rw [rawCobDifferential_leibniz21, relativeRawDifferential_unit21 S st j, mul_zero, add_zero,
    rawCobDifferential_leibniz21, relativeRawDifferential_unit21 S st i, zero_mul, zero_add,
    relativeRawParity_unit21 S st i, map_mul, map_mul]

#print axioms relativeProjectedRawD_sandwich_originalProject21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
