import D5ActualMeetModuleSheafness
import Mathlib.CategoryTheory.Whiskering

/-! Apply the actual meet-with-U coefficient to a morphism of
the original sheaves of modules, on the real intersected opens. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {M T : X.Modules}

def nativeActualMeetCoefficientModuleMap (U : X.Opens) (q : M ⟶ T) :
    nativeActualMeetCoefficientSheaf U M ⟶ nativeActualMeetCoefficientSheaf U T := by
  let G := (nativeActualMeetOpenFunctor U).op
  let η : nativeActualMeetSections U M ⟶ nativeActualMeetSections U T :=
    Functor.whiskerLeft G ((PresheafOfModules.toPresheaf X.ringCatSheaf.val).map q.val)
  refine ⟨PresheafOfModules.homMk η ?_⟩
  intro V r x
  let W := V.unop ⊓ U
  let a : V ⟶ op W := (homOfLE (inf_le_left : W ≤ V.unop)).op
  let Q : chartSections W M →ₗ[chartRing W] chartSections W T := (q.val.app (op W)).hom
  let c : chartRing W := (X.ringCatSheaf.val.map a).hom r
  let y : chartSections W M := x
  change Q (c • y) = c • Q y
  exact map_smul Q c y

theorem nativeActualMeetCoefficientModuleMap_sections (U : X.Opens) (q : M ⟶ T)
    (V : X.Opens) (x : chartSections (V ⊓ U) M) :
    (nativeActualMeetCoefficientModuleMap U q).val.app (op V) x =
      q.val.app (op (V ⊓ U)) x := rfl

#print axioms nativeActualMeetCoefficientModuleMap
#print axioms nativeActualMeetCoefficientModuleMap_sections
end HigherReconstruction.D5ActualAffine
end
