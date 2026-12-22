import D5ActualMeetEndModuleSheafEvaluationLinear
import D5ActualMeetEndModuleSheafAffineEvaluation

/-! Intrinsic O-linear affine evaluation of the same original End
sheaf, formed from its actual evaluation and actual inverse lift. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

def nativeActualMeetEndModuleSheafAffineEvalLinearEquiv
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (point : NativeActualTPointwiseSplit T j.opensRange) :
    (chartSections j.opensRange (nativeActualMeetEndModuleSheaf T) : Type u)
      ≃ₗ[X.presheaf.obj (op j.opensRange)] NativeActualEndOnOpen T j.opensRange :=
  LinearEquiv.ofBijective (nativeActualMeetEndModuleSheafEvaluationLinear j.opensRange T)
    (nativeActualMeetEndModuleSheafEvaluation_bijective j T point)

theorem nativeActualMeetEndModuleSheafAffineEvalLinearEquiv_apply
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (point : NativeActualTPointwiseSplit T j.opensRange)
    (F : chartSections j.opensRange (nativeActualMeetEndModuleSheaf T)) :
    nativeActualMeetEndModuleSheafAffineEvalLinearEquiv j T point F =
      nativeActualMeetInsideEndRead j.opensRange j.opensRange le_rfl T F := rfl

#print axioms nativeActualMeetEndModuleSheafAffineEvalLinearEquiv
#print axioms nativeActualMeetEndModuleSheafAffineEvalLinearEquiv_apply
end HigherReconstruction.D5ActualAffine
end
