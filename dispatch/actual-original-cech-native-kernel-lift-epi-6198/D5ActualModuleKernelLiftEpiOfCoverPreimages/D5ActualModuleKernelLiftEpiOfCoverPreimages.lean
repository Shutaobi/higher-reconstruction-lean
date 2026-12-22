import D5ActualModuleEpiOfCoverSectionLifts
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! Exactness criterion for actual scheme modules: if a section
killed by g has an f-preimage on the indicated opens, the actual
map into the kernel of g is epi. Evaluation is only used to
preserve the kernel's equalizer, not to preserve epimorphisms. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u v

variable {X : Scheme.{u}} {M N P : X.Modules} {I : Type v}

theorem nativeActualModuleKernelInclusion_sections_injective
    (g : N ⟶ P) (V : X.Opens) :
    Function.Injective (fun y : chartSections V (kernel g) => (kernel.ι g).val.app (op V) y) := by
  let E := SheafOfModules.evaluation.{u} X.ringCatSheaf (op V)
  have mono : Mono (E.map (kernel.ι g)) :=
    Fork.IsLimit.mono (isLimitOfHasEqualizerOfPreservesLimit E g (0 : N ⟶ P))
  exact (ModuleCat.mono_iff_injective (E.map (kernel.ι g))).mp mono

theorem nativeActualModule_kernelLift_epi_of_cover_preimages
    (f : M ⟶ N) (g : N ⟶ P) (zero : f ≫ g = 0)
    (U : X.Opens → I → X.Opens)
    (inc : ∀ V i, U V i ≤ V) (cover : ∀ V, V ≤ ⨆ i, U V i)
    (hasPreimage : ∀ (V : X.Opens) (i : I) (c : chartSections (U V i) N),
      g.val.app (op (U V i)) c = 0 →
        ∃ x : chartSections (U V i) M, f.val.app (op (U V i)) x = c) :
    Epi (kernel.lift g f zero) := by
  apply nativeActualModule_epi_of_cover_section_lifts (kernel.lift g f zero) U inc cover
  intro V z i
  let W := U V i
  let y : chartSections W (kernel g) := nativeActualSectionsRestriction V W (inc V i) (kernel g) z
  let c : chartSections W N := (kernel.ι g).val.app (op W) y
  have closed : g.val.app (op W) c = 0 :=
    congrArg (fun j : kernel g ⟶ P => j.val.app (op W) y) (kernel.condition g)
  obtain ⟨x, hx⟩ := hasPreimage V i c closed
  refine ⟨x, ?_⟩
  apply nativeActualModuleKernelInclusion_sections_injective g W
  exact (congrArg (fun j : M ⟶ N => j.val.app (op W) x) (kernel.lift_ι g f zero)).trans hx

#print axioms nativeActualModuleKernelInclusion_sections_injective
#print axioms nativeActualModule_kernelLift_epi_of_cover_preimages
end HigherReconstruction.D5ActualAffine
end
