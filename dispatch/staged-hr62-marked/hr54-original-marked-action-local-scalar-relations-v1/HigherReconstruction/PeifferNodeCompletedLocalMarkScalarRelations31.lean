import HigherReconstruction.PeifferNodeCompletedLiteralOverlap31

/-! Local coefficient equalities needed by the original marked
operators on the two original completed charts. These are in the
two chart rings themselves, not equalities only after restriction
to their completed Laurent overlap. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u

private theorem tensorNodeLocalScalarTransition31
    (D A F : Type*) [CommRing D] [CommRing A] [CommRing F] [Algebra D A] [Algebra D F]
    (x y : D) (xF yF : F) (t : A)
    (hx : algebraMap D F x = xF) (hy : algebraMap D F y = yF)
    (h : algebraMap D A x * t = algebraMap D A y) :
    (xF ⊗ₜ[D] (1 : A)) * ((1 : F) ⊗ₜ[D] t) = yF ⊗ₜ[D] (1 : A) := by
  subst xF
  subst yF
  rw [Algebra.TensorProduct.tmul_one_eq_one_tmul x,
    Algebra.TensorProduct.tmul_one_eq_one_tmul y,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, h]

variable (k : Type u) [Field k]

private def literalNodeCompletedLocalScalarRelU31 :=
  @tensorNodeLocalScalarTransition31 ↥(cone k) ↥(chartU k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)

private def literalNodeCompletedLocalScalarRelW31 :=
  @tensorNodeLocalScalarTransition31 ↥(cone k) ↥(chartW k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartW k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeWAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)

def literalNodeCompletedLocalMarkUT31 :=
  literalNodeCompletedLocalScalarRelU31 k (cU k) (cW k) (reflection k).u (reflection k).w
    (literalNodeTInU31 k) (evalU (reflection k) (formalS k)) (evalW (reflection k) (formalS k))
    (Subtype.ext (UT k))

def literalNodeCompletedLocalMarkWT31 :=
  literalNodeCompletedLocalScalarRelU31 k (cW k) (cV k) (reflection k).w (reflection k).v
    (literalNodeTInU31 k) (evalW (reflection k) (formalS k)) (evalV (reflection k) (formalS k))
    (Subtype.ext (WT k))

def literalNodeCompletedLocalMarkWJ31 :=
  literalNodeCompletedLocalScalarRelW31 k (cW k) (cU k) (reflection k).w (reflection k).u
    (literalNodeJInW31 k) (evalW (reflection k) (formalS k)) (evalU (reflection k) (formalS k))
    (Subtype.ext (WJ k))

def literalNodeCompletedLocalMarkVJ31 :=
  literalNodeCompletedLocalScalarRelW31 k (cV k) (cW k) (reflection k).v (reflection k).w
    (literalNodeJInW31 k) (evalV (reflection k) (formalS k)) (evalW (reflection k) (formalS k))
    (Subtype.ext (VJ k))

#print axioms literalNodeCompletedLocalMarkUT31
#print axioms literalNodeCompletedLocalMarkWT31
#print axioms literalNodeCompletedLocalMarkWJ31
#print axioms literalNodeCompletedLocalMarkVJ31
end HigherReconstruction.ResidueDual.Node.Cech
end
