import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic

/-! A monomorphism of actual scheme module sheaves is injective on
sections of the same open, by evaluating its normal-mono equalizer.
No surjectivity or derived comparison of section functors is asserted. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} {E I : X.Modules}

theorem nativeActualModuleMono_sectionInjective (j : E ⟶ I) [Mono j] (V : X.Opensᵒᵖ) :
    Function.Injective (fun z : E.val.obj V => j.val.app V z) := by
  let F := SheafOfModules.evaluation.{u} X.ringCatSheaf V
  let J := normalMonoOfMono j
  have w : j ≫ J.g = j ≫ (0 : I ⟶ J.Z) := by rw [J.w, comp_zero]
  have h : IsLimit (Fork.ofι j w) := J.isLimit
  have mono : Mono (F.map j) := Fork.IsLimit.mono (isLimitForkMapOfIsLimit F w h)
  exact (ModuleCat.mono_iff_injective (F.map j)).mp mono

#print axioms nativeActualModuleMono_sectionInjective
end HigherReconstruction.D5ActualAffine
end
