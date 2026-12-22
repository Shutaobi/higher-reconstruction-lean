import HigherReconstruction.PeifferNodeCompletedLiteralOverlap31
import HigherReconstruction.PeifferNodeCompletedBlowupFrame31

/-! The second column of the original marked matrices, on the exact
completed charts. These scalar coordinates are the original printed
u, w, v, not unrelated elements chosen in the overlap ring. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

section Thin
variable (D A C B F : Type*) [CommRing D] [CommRing A] [CommRing C] [CommRing B] [CommRing F]
  [Algebra D A] [Algebra D C] [Algebra D B] [Algebra D F]
  [Algebra A B] [Algebra C B] [IsScalarTower D A B] [IsScalarTower D C B]

private theorem tensorNodeBaseFrame31 (x y : D) (j : B)
    (h : algebraMap D B x * j = algebraMap D B y) :
    algebraMap F (F ⊗[D] B) (algebraMap D F x) * ((1 : F) ⊗ₜ[D] j) =
      algebraMap F (F ⊗[D] B) (algebraMap D F y) := by
  change ((algebraMap D F x) ⊗ₜ[D] (1 : B)) * ((1 : F) ⊗ₜ[D] j) =
    (algebraMap D F y) ⊗ₜ[D] (1 : B)
  rw [Algebra.TensorProduct.tmul_one_eq_one_tmul x,
    Algebra.TensorProduct.tmul_one_eq_one_tmul y,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, h]

private theorem tensorNodeChartScalarFrame31 (x y : D) (xF yF : F) (j : B)
    (hx : algebraMap D F x = xF) (hy : algebraMap D F y = yF)
    (h : algebraMap D B x * j = algebraMap D B y) :
    literalTensorNodeRestriction31 D A B F (algebraMap F (F ⊗[D] A) xF) *
        ((1 : F) ⊗ₜ[D] j) =
      literalTensorNodeRestriction31 D C B F (algebraMap F (F ⊗[D] C) yF) := by
  subst xF
  subst yF
  simpa only [AlgHom.commutes] using tensorNodeBaseFrame31 D B F x y j h
end Thin

variable (k : Type u) [Field k]

private def literalNodeCompletedChartScalarWToU31 :=
  @tensorNodeChartScalarFrame31 ↥(cone k) ↥(chartW k) ↥(chartU k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartW k)))
    (inferInstanceAs (CommRing ↥(chartU k))) (inferInstanceAs (CommRing (Laurent k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeWAlgebra31 k) (literalNodeOriginalConeUAlgebra31 k)
    (literalNodeOriginalConeOverlapAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeOverlapWAlgebra31 k) (literalNodeOverlapUAlgebra31 k)
    (literalNodeOriginalConeWTower31 k) (literalNodeOriginalConeUTower31 k)

private def literalNodeCompletedChartScalarUToW31 :=
  @tensorNodeChartScalarFrame31 ↥(cone k) ↥(chartU k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(chartW k))) (inferInstanceAs (CommRing (Laurent k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalConeWAlgebra31 k)
    (literalNodeOriginalConeOverlapAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeOverlapUAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeUTower31 k) (literalNodeOriginalConeWTower31 k)

/-- For j(a), the W top-right entry is w; change the source line
frame by J=T⁻¹ to obtain the U top-right entry u. -/
def literalNodeCompletedUpperAOverlapJ31 :=
  literalNodeCompletedChartScalarWToU31 k (cW k) (cU k)
    (reflection k).w (reflection k).u (literalNodeRatioShift31 k (-1))
    (evalW (reflection k) (formalS k)) (evalU (reflection k) (formalS k)) (WJ k)

/-- For j(b), the same negative frame carries v to w. -/
def literalNodeCompletedUpperBOverlapJ31 :=
  literalNodeCompletedChartScalarWToU31 k (cV k) (cW k)
    (reflection k).v (reflection k).w (literalNodeRatioShift31 k (-1))
    (evalV (reflection k) (formalS k)) (evalW (reflection k) (formalS k)) (VJ k)

/-- The inverse direction uses the positive frame at the same overlap. -/
def literalNodeCompletedUpperAOverlapT31 :=
  literalNodeCompletedChartScalarUToW31 k (cU k) (cW k)
    (reflection k).u (reflection k).w (literalNodeRatioShift31 k 1)
    (evalU (reflection k) (formalS k)) (evalW (reflection k) (formalS k)) (UT k)

def literalNodeCompletedUpperBOverlapT31 :=
  literalNodeCompletedChartScalarUToW31 k (cW k) (cV k)
    (reflection k).w (reflection k).v (literalNodeRatioShift31 k 1)
    (evalW (reflection k) (formalS k)) (evalV (reflection k) (formalS k)) (WT k)

#print axioms literalNodeCompletedUpperAOverlapJ31
#print axioms literalNodeCompletedUpperBOverlapJ31
#print axioms literalNodeCompletedUpperAOverlapT31
#print axioms literalNodeCompletedUpperBOverlapT31
end HigherReconstruction.ResidueDual.Node.Cech
end
