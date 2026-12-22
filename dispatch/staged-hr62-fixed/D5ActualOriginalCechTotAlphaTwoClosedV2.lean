import D5ActualOriginalCechTotDegreeTwoClosedCoordinates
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

private theorem originalTotAlphaTwo_section_closed
    (s : chartSections V P.2.2.J)
    (hs : ((P.secondCokernelTail next).d₁.val.app (op V) s : chartSections V next.J) = 0) :
    nativeD5OriginalCechTotDifferentialTwo K P next V
      (nativeD5OriginalCechTotAlphaTwo K P V s) = 0 := by
  let d₂ : P.2.2.J ⟶ next.J := (P.secondCokernelTail next).d₁
  let a : NativeD5OriginalCechSectionSlots K P.2.2.J V 0 :=
    nativeD5OriginalCechSectionAugmentation K P.2.2.J V s
  let y : NativeD5OriginalCechTotDegreeTwo K P V := (0,0,a)
  have hy : nativeD5OriginalCechTotAlphaTwo K P V s = y := rfl
  have h₀ : nativeD5OriginalCechSectionDifferential K P.1.J V 2 y.1 = 0 :=
    map_zero (nativeD5OriginalCechSectionDifferential K P.1.J V 2)
  have h₁ : nativeD5OriginalCechSectionDifferential K P.2.1.J V 1 y.2.1 +
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 y.1 = 0 :=
    (congrArg₂ (fun x z : NativeD5OriginalCechSectionSlots K P.2.1.J V 2 => x + z)
      (map_zero (nativeD5OriginalCechSectionDifferential K P.2.1.J V 1))
      (map_zero (nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2))).trans (add_zero 0)
  have hH : nativeD5OriginalCechSectionDifferential K P.2.2.J V 0 a = 0 :=
    DFunLike.congr_fun
      (nativeD5OriginalCechSectionDifferential_comp_augmentation_zero K P.2.2.J V) s
  have h₂ : nativeD5OriginalCechSectionDifferential K P.2.2.J V 0 y.2.2 -
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1 y.2.1 = 0 :=
    (congrArg₂ (fun x z : NativeD5OriginalCechSectionSlots K P.2.2.J V 1 => x - z) hH
      (map_zero (nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 1))).trans (sub_self 0)
  let A := nativeD5OriginalCechSectionAugmentation K next.J V
  have h₃ : nativeD5OriginalCechCochainsOnMorphism K d₂ V 0 y.2.2 = 0 := by
    calc
      _ = A (d₂.val.app (op V) s) :=
        nativeD5OriginalCechCochainsOnMorphism_augmentation K V d₂ s
      _ = A 0 := congrArg (fun x : chartSections V next.J => A x) hs
      _ = 0 := map_zero A
  have hzero : nativeD5OriginalCechTotDifferentialTwo K P next V y = 0 :=
    nativeD5OriginalCechTotDifferentialTwo_zero_of_coordinates K P next V y h₀ h₁ h₂ h₃
  exact (congrArg (fun x : NativeD5OriginalCechTotDegreeTwo K P V =>
    nativeD5OriginalCechTotDifferentialTwo K P next V x) hy).trans hzero

theorem nativeD5OriginalCechTotAlphaTwo_kernel_closed
    (k : LinearMap.ker ((P.secondCokernelTail next).d₁.val.app (op V)).hom) :
    nativeD5OriginalCechTotDifferentialTwo K P next V
      (nativeD5OriginalCechTotAlphaTwo K P V k.val) = 0 :=
  originalTotAlphaTwo_section_closed K P next V k.val (LinearMap.mem_ker.mp k.property)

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
