import D5ActualOriginalCechTotDegreeThreeTerms
import D5ActualOriginalCechSectionAugmentationZero

/-! The original degree-two vertical kernel maps to closed total
cochains by the literal horizontal augmentation. The second theorem
uses the very negative section in the signed same-U boundary. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (next : InjectivePresentation (cokernel P.2.2.f))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechTotAlphaTwo_kernel_closed
    (k : LinearMap.ker ((P.secondCokernelTail next).d₁.val.app (op V)).hom) :
    nativeD5OriginalCechTotDifferentialTwo K P next V
      (nativeD5OriginalCechTotAlphaTwo K P V k.val) = 0 := by
  let d₂ : P.2.2.J ⟶ next.J := (P.secondCokernelTail next).d₁
  let a := nativeD5OriginalCechSectionAugmentation K P.2.2.J V k.val
  have hk : (d₂.val.app (op V) k.val : chartSections V next.J) = 0 :=
    LinearMap.mem_ker.mp k.property
  have hH : nativeD5OriginalCechSectionDifferential K P.2.2.J V 0 a = 0 :=
    DFunLike.congr_fun
      (nativeD5OriginalCechSectionDifferential_comp_augmentation_zero K P.2.2.J V) k.val
  have hV : nativeD5OriginalCechCochainsOnMorphism K d₂ V 0 a = 0 := by
    calc
      _ = nativeD5OriginalCechSectionAugmentation K next.J V (d₂.val.app (op V) k.val) :=
        nativeD5OriginalCechCochainsOnMorphism_augmentation K V d₂ k.val
      _ = nativeD5OriginalCechSectionAugmentation K next.J V 0 :=
        congrArg (fun x : chartSections V next.J => nativeD5OriginalCechSectionAugmentation K next.J V x) hk
      _ = 0 := map_zero (nativeD5OriginalCechSectionAugmentation K next.J V)
  have hA : nativeD5OriginalCechTotAlphaTwo K P V k.val = (0,0,a) := rfl
  rw [hA, nativeD5OriginalCechTotDifferentialTwo_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change nativeD5OriginalCechSectionDifferential K P.1.J V 2 0 = 0
    exact map_zero (nativeD5OriginalCechSectionDifferential K P.1.J V 2)
  · change nativeD5OriginalCechSectionDifferential K P.2.1.J V 1 0 +
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 0 = 0
    rw [map_zero, map_zero, add_zero]
  · change nativeD5OriginalCechSectionDifferential K P.2.2.J V 0 a -
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1 0 = 0
    rw [map_zero, sub_zero, hH]
  · exact hV

theorem nativeD5OriginalCechTotAlphaTwo_negative_closed
    (z : chartSections V (cokernel P.2.1.f)) :
    let k := (P.secondCokernelTail next).firstCokernelSectionsIntoKernel (op V) (-z)
    nativeD5OriginalCechTotDifferentialTwo K P next V
      (nativeD5OriginalCechTotAlphaTwo K P V k.val) = 0 :=
  nativeD5OriginalCechTotAlphaTwo_kernel_closed K P next V
    ((P.secondCokernelTail next).firstCokernelSectionsIntoKernel (op V) (-z))

#print axioms nativeD5OriginalCechTotAlphaTwo_kernel_closed
#print axioms nativeD5OriginalCechTotAlphaTwo_negative_closed
end HigherReconstruction.D5ActualAffine
end
