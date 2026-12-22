import D5ActualOriginalCechTotDegreeTwoTerms
import D5ActualOriginalCechSectionAugmentationZero

/-! The same original vertical boundary enters total degree two with
the literal primitive (0, Aug s). This is an identity for the actual
ordered total map D₁, independent of the outgoing degree-two map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {E : (literalSixChartScheme K).Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechTotAlphaTwo_boundary_read
    (s : chartSections V P.2.1.J) :
    nativeD5OriginalCechTotAlphaTwo K P V (P.d₁.val.app (op V) s) =
      nativeD5OriginalCechTotDifferentialOne K P V
        (0, nativeD5OriginalCechSectionAugmentation K P.2.1.J V s) := by
  let a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0 :=
    nativeD5OriginalCechSectionAugmentation K P.2.1.J V s
  let z : chartSections V P.2.2.J := P.d₁.val.app (op V) s
  let b : NativeD5OriginalCechSectionSlots K P.2.2.J V 0 :=
    nativeD5OriginalCechSectionAugmentation K P.2.2.J V z
  have hH : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a = 0 :=
    DFunLike.congr_fun
      (nativeD5OriginalCechSectionDifferential_comp_augmentation_zero K P.2.1.J V) s
  have hV : nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a = b :=
    nativeD5OriginalCechCochainsOnMorphism_augmentation K V P.d₁ s
  change ((0 : NativeD5OriginalCechSectionSlots K P.1.J V 2),
      (0 : NativeD5OriginalCechSectionSlots K P.2.1.J V 1), b) =
    (nativeD5OriginalCechSectionDifferential K P.1.J V 1 0,
      nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a -
        nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 0,
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a)
  refine Prod.ext ?_ (Prod.ext ?_ hV.symm)
  · exact (map_zero (nativeD5OriginalCechSectionDifferential K P.1.J V 1)).symm
  · have hc : nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 0 = 0 :=
      map_zero (nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1)
    have hm : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a -
        nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 0 = 0 :=
      (congrArg₂ (fun x y : NativeD5OriginalCechSectionSlots K P.2.1.J V 1 => x - y)
        hH hc).trans (sub_self (0 : NativeD5OriginalCechSectionSlots K P.2.1.J V 1))
    exact hm.symm

theorem nativeD5OriginalCechTotAlphaTwo_boundary_mem
    (s : chartSections V P.2.1.J) :
    nativeD5OriginalCechTotAlphaTwo K P V (P.d₁.val.app (op V) s) ∈
      Set.range (nativeD5OriginalCechTotDifferentialOne K P V) :=
  ⟨(0, nativeD5OriginalCechSectionAugmentation K P.2.1.J V s),
    (nativeD5OriginalCechTotAlphaTwo_boundary_read K P V s).symm⟩

#print axioms nativeD5OriginalCechTotAlphaTwo_boundary_read
#print axioms nativeD5OriginalCechTotAlphaTwo_boundary_mem
end HigherReconstruction.D5ActualAffine
end
