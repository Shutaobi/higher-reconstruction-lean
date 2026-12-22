import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Source-only first adapter: evaluate the actual module-sheaf morphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}}

abbrev chartRing (W : X.Opens) : RingCat.{u} :=
  X.ringCatSheaf.val.obj (op W)

abbrev chartSections (W : X.Opens) (T : X.Modules) : ModuleCat.{u} (chartRing W) :=
  (SheafOfModules.evaluation X.ringCatSheaf (op W)).obj T

def evalLinear (W : X.Opens) (T : X.Modules) (f : T ⟶ T) :
    chartSections W T →ₗ[chartRing W] chartSections W T :=
  ((SheafOfModules.evaluation X.ringCatSheaf (op W)).map f).hom

theorem evalLinear_apply (W : X.Opens) (T : X.Modules) (f : T ⟶ T)
    (x : chartSections W T) :
    evalLinear W T f x = f.val.app (op W) x := rfl

/-- Evaluating an endomorphism commutes with the actual restriction of the module sheaf. -/
theorem evalLinear_restrict (U W : X.Opens) (h : W ≤ U) (T : X.Modules) (f : T ⟶ T)
    (x : chartSections U T) :
    evalLinear W T f (T.val.map (homOfLE h).op x) =
      T.val.map (homOfLE h).op (evalLinear U T f x) :=
  PresheafOfModules.naturality_apply f.val (homOfLE h).op x

#print axioms evalLinear
#print axioms evalLinear_apply
#print axioms evalLinear_restrict

end HigherReconstruction.D5ActualAffine
end
