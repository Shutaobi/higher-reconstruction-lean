import D5ActualModulePresheafCokernelSectionImage
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-! The sheafification arrow of the literal presheaf-cokernel
factor reads the original sheaf quotient on each section.
In particular the target is the same cokernel, not an
independently substituted sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

attribute [local instance] Types.instFunLike Types.instConcreteCategory

universe u
variable {X : Scheme.{u}} {E I : X.Modules}

def nativeActualModulePresheafCokernelSheafifyToLiteral (j : E ⟶ I) :
    (PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.val)).obj
      (cokernel j.val) ⟶ cokernel j :=
  (PresheafOfModules.sheafificationHomEquiv.{u} (𝟙 X.ringCatSheaf.val)).symm
    (nativeActualModulePresheafCokernelToLiteral j)

theorem nativeActualModulePresheafCokernelSheafifyToLiteral_sectionRead
    (j : E ⟶ I) (V : X.Opensᵒᵖ) (x : I.val.obj V) :
    (nativeActualModulePresheafCokernelSheafifyToLiteral j).val.app V
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) (cokernel j.val).presheaf).app V
        ((cokernel.π j.val).app V x)) =
      (cokernel.π j).val.app V x := by
  let R := X.ringCatSheaf.val
  let J := Opens.grothendieckTopology X
  let Q := cokernel j.val
  let p := nativeActualModulePresheafCokernelToLiteral j
  let e := nativeActualModulePresheafCokernelSheafifyToLiteral j
  let H := PresheafOfModules.sheafificationHomEquiv.{u} (𝟙 R) (P := Q) (F := cokernel j)
  have he : H e = p := H.apply_symm_apply p
  have hp : (PresheafOfModules.toPresheaf R).map p =
      CategoryTheory.toSheafify J Q.presheaf ≫ (PresheafOfModules.toPresheaf R).map e.val := by
    calc
      _ = (PresheafOfModules.toPresheaf R).map (H e) :=
        congrArg (fun p' : Q ⟶ (cokernel j).val => (PresheafOfModules.toPresheaf R).map p') he.symm
      _ = _ := PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def (𝟙 R) e
  have hp' := congrArg (fun m : Q.presheaf ⟶ (cokernel j).val.presheaf =>
      m.app V ((cokernel.π j.val).app V x)) hp
  have hf' := congrArg (fun m : I.val ⟶ (cokernel j).val => m.app V x)
    (nativeActualModulePresheafCokernelToLiteral_fac j)
  exact hp'.symm.trans hf'

#print axioms nativeActualModulePresheafCokernelSheafifyToLiteral
#print axioms nativeActualModulePresheafCokernelSheafifyToLiteral_sectionRead
end HigherReconstruction.D5ActualAffine
end
