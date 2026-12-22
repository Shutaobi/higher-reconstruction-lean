import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarInternalGradedAlgebra21

/-! The bilinear products on the original homogeneous pieces read
ordinary multiplication in the same normalized quotient algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

def normalizedCobGradedMul21 {p q n : ℤ} (e : p+q=n) :
    ↥(normalizedCobIntegralPiece21 k u p) →ₗ[k]
      ↥(normalizedCobIntegralPiece21 k u q) →ₗ[k] ↥(normalizedCobIntegralPiece21 k u n) where
  toFun x :=
    { toFun y := ⟨x.val*y.val, by
        rw [← e]
        exact normalizedCobIntegralPiece_mul21 u x.property y.property⟩
      map_add' y z := Subtype.ext (mul_add x.val y.val z.val)
      map_smul' a y := Subtype.ext (Algebra.mul_smul_comm a x.val y.val) }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (add_mul x.val y.val z.val)
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    exact Subtype.ext (smul_mul_assoc a x.val y.val)

theorem normalizedCobGradedMul_read21 {p q n : ℤ} (e : p+q=n)
    (x : normalizedCobIntegralPiece21 k u p) (y : normalizedCobIntegralPiece21 k u q) :
    (normalizedCobGradedMul21 u e x y).val = x.val*y.val :=
  rfl

#print axioms normalizedCobGradedMul21
#print axioms normalizedCobGradedMul_read21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
