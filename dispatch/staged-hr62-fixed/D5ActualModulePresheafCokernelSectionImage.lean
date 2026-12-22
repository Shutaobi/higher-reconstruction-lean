import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! The presheaf cokernel of the same module-sheaf arrow maps into
its literal sheaf cokernel. On every open the presheaf quotient
surjects on sections and the factor arrow has exactly the image
of the original sheaf quotient. No pointwise surjectivity of the
sheaf quotient itself is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} {E I : X.Modules}

private theorem nativeActualModulePresheafCokernelCondition (j : E ⟶ I) :
    j.val ≫ (cokernel.π j).val = 0 :=
  congrArg (fun a : E ⟶ cokernel j => a.val) (cokernel.condition j)

def nativeActualModulePresheafCokernelToLiteral (j : E ⟶ I) :
    cokernel j.val ⟶ (cokernel j).val :=
  cokernel.desc j.val (cokernel.π j).val (nativeActualModulePresheafCokernelCondition j)

theorem nativeActualModulePresheafCokernelToLiteral_fac (j : E ⟶ I) :
    cokernel.π j.val ≫ nativeActualModulePresheafCokernelToLiteral j = (cokernel.π j).val :=
  cokernel.π_desc j.val (cokernel.π j).val (nativeActualModulePresheafCokernelCondition j)

theorem nativeActualModulePresheafCokernel_sectionSurjective (j : E ⟶ I)
    (V : X.Opensᵒᵖ) :
    Function.Surjective (fun x : I.val.obj V => (cokernel.π j.val).app V x) := by
  let F := PresheafOfModules.evaluation.{u} X.ringCatSheaf.val V
  letI : Epi (F.map (cokernel.π j.val)) :=
    epi_of_isColimit_cofork (isColimitOfHasCokernelOfPreservesColimit F j.val)
  exact (ModuleCat.epi_iff_surjective (F.map (cokernel.π j.val))).1 inferInstance

theorem nativeActualModulePresheafCokernelToLiteral_sectionImage (j : E ⟶ I)
    (V : X.Opensᵒᵖ) :
    Set.range (fun x : I.val.obj V => (cokernel.π j).val.app V x) =
      Set.range (fun y : (cokernel j.val).obj V => (nativeActualModulePresheafCokernelToLiteral j).app V y) := by
  let p := nativeActualModulePresheafCokernelToLiteral j
  let q := cokernel.π j.val
  have h (x : I.val.obj V) : p.app V (q.app V x) = (cokernel.π j).val.app V x :=
    congrArg (fun a : I.val ⟶ (cokernel j).val => a.app V x)
      (nativeActualModulePresheafCokernelToLiteral_fac j)
  ext z
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨q.app V x, (h x).trans hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := nativeActualModulePresheafCokernel_sectionSurjective j V y
    exact ⟨x, (h x).symm.trans
      ((congrArg (fun t : (cokernel j.val).obj V => p.app V t) hx).trans hy)⟩

#print axioms nativeActualModulePresheafCokernelToLiteral_fac
#print axioms nativeActualModulePresheafCokernel_sectionSurjective
#print axioms nativeActualModulePresheafCokernelToLiteral_sectionImage
end HigherReconstruction.D5ActualAffine
end
