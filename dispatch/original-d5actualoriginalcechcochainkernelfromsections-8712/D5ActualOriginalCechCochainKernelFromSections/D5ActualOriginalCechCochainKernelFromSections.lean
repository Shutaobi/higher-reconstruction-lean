import D5ActualOriginalCechSectionCoefficientMorphism
import D5ActualModuleKernelSectionPreimage
import D5ActualModuleMonoSectionInjectivity

/-! Kernels on the genuine ordered six-cover. Left exactness on every
actual open is reused on the concrete finite product of its windows,
preserving the literal categorical kernel arrow. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {M N : (literalSixChartScheme K).Modules}
variable (g : M ⟶ N) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechCochainsOnMorphism_injective_of_mono [Mono g]
    (n : ℕ) :
    Function.Injective (fun c : NativeD5OriginalCechSectionSlots K M V n =>
      nativeD5OriginalCechCochainsOnMorphism K g V n c) := by
  intro c d h
  funext s
  let W := nativeD5OriginalCechWindow K V s.val
  have hs : nativeD5OriginalCechCoefficientOnMorphism K g V s.val (c s) =
      nativeD5OriginalCechCoefficientOnMorphism K g V s.val (d s) :=
    congrFun h s
  have hv : (g.val.app (op W) (c s) : chartSections W N) = g.val.app (op W) (d s) :=
    (nativeD5OriginalCechCoefficientOnMorphism_read K g V s.val (c s)).symm.trans
      (hs.trans (nativeD5OriginalCechCoefficientOnMorphism_read K g V s.val (d s)))
  exact nativeActualModuleMono_sectionInjective g (op W) hv

theorem nativeD5OriginalCechCochainsOnMorphism_kernel_preimage (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K M V n)
    (hc : nativeD5OriginalCechCochainsOnMorphism K g V n c = 0) :
    ∃ y : NativeD5OriginalCechSectionSlots K (kernel g) V n,
      nativeD5OriginalCechCochainsOnMorphism K (kernel.ι g) V n y = c := by
  have hlift (s : Intersection 6 n) :
      ∃ y : NativeD5OriginalCechSectionCoefficient K (kernel g) V s.val,
        nativeD5OriginalCechCoefficientOnMorphism K (kernel.ι g) V s.val y = c s := by
    let W := nativeD5OriginalCechWindow K V s.val
    have hs : nativeD5OriginalCechCoefficientOnMorphism K g V s.val (c s) = 0 :=
      congrFun hc s
    have hgs : (g.val.app (op W) (c s) : chartSections W N) = 0 :=
      (nativeD5OriginalCechCoefficientOnMorphism_read K g V s.val (c s)).symm.trans hs
    obtain ⟨y, hy⟩ := nativeActualModuleKernel_sectionPreimage g (op W) (c s) hgs
    exact ⟨y, (nativeD5OriginalCechCoefficientOnMorphism_read K (kernel.ι g) V s.val y).trans hy⟩
  choose y hy using hlift
  exact ⟨y, funext hy⟩

#print axioms nativeD5OriginalCechCochainsOnMorphism_injective_of_mono
#print axioms nativeD5OriginalCechCochainsOnMorphism_kernel_preimage
end HigherReconstruction.D5ActualAffine
end
