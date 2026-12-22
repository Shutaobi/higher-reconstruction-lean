import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarFreeParityInduction21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarGeneratorSquare21

/-! Extend square zero from the exact raw generators to the same free
algebra. The scalar and product rules are those of the actual raw
upper-matrix derivation; no quotient or independent model is involved. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (m : Ops k (Sigma J))

theorem rawCobDifferential_square_apply21 (hm : ContactDescent.Small.Minimal (susp J) m)
    (x : RawBlockAlgebra21 k J) :
    rawCobDifferential21 m (rawCobDifferential21 m x) = 0 := by
  induction x using FreeAlgebra.induction with
  | grade0 a =>
    rw [rawCobDifferential_scalar21 m,map_zero]
  | grade1 b =>
    change rawCobDifferential21 m (rawCobDifferential21 m (bareBlock21 k b)) = 0
    exact rawCobDifferential_square_block21 m hm b
  | mul x y hx hy =>
    rw [rawCobDifferential_square_leibniz21 m hm,hx,hy,zero_mul,mul_zero,add_zero]
  | add x y hx hy =>
    simp only [map_add,hx,hy,zero_add]

theorem rawCobDifferential_square21 (hm : ContactDescent.Small.Minimal (susp J) m) :
    (rawCobDifferential21 m).comp (rawCobDifferential21 m) = 0 :=
  LinearMap.ext (rawCobDifferential_square_apply21 m hm)

#print axioms rawCobDifferential_square_apply21
#print axioms rawCobDifferential_square21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
