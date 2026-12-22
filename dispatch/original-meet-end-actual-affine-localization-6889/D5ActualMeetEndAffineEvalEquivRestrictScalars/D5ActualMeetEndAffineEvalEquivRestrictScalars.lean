import D5ActualMeetEndModuleSheafEvaluationLinear
import D5ActualSectionsEndQCLocalization

/-! Both scalars on the lower actual open come from the same ring
restriction upstairs, so its evaluation equivalence can be read
over that upstairs ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetEndEvalEquiv_restrictScalars (W V : X.Opens) (h : V ≤ W) (T : X.Modules)
    (e : (chartSections V (nativeActualMeetEndModuleSheaf T) : Type u)
      ≃ₗ[X.presheaf.obj (op V)] NativeActualEndOnOpen T V) :
    letI : Module (X.presheaf.obj (op W)) (chartSections V (nativeActualMeetEndModuleSheaf T)) :=
      nativeActualSectionModule W V h (nativeActualMeetEndModuleSheaf T)
    letI : Module (X.presheaf.obj (op W)) (NativeActualEndOnOpen T V) :=
      nativeActualEndOnOpenModule W V h T
    (chartSections V (nativeActualMeetEndModuleSheaf T) : Type u)
      ≃ₗ[X.presheaf.obj (op W)] NativeActualEndOnOpen T V := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := X.presheaf.obj (op V)
  let E := nativeActualMeetEndModuleSheaf T
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module R (chartSections V E) := nativeActualSectionModule W V h E
  letI : Module R (NativeActualEndOnOpen T V) := nativeActualEndOnOpenModule W V h T
  letI : IsScalarTower R D (chartSections V E) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R D (NativeActualEndOnOpen T V) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact e.restrictScalars R

#print axioms nativeActualMeetEndEvalEquiv_restrictScalars
end HigherReconstruction.D5ActualAffine
end
