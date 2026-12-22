import D5ActualOriginalCechSectionCoefficientMorphismLaws
import D5ActualModuleKernelSectionPreimage

/-! Correct a chosen degree-one lift by the image of a kernel
primitive, using the actual signed differential and `kernel.ι`.
The equality of the corrected lift after projection has no
vanishing or comparison theorem as an input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {M N : (literalSixChartScheme K).Modules}
variable (g : M ⟶ N) (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalCechCochainsOnMorphism_kernel_comp_zero (n : ℕ)
    (a : NativeD5OriginalCechSectionSlots K (kernel g) V n) :
    nativeD5OriginalCechCochainsOnMorphism K g V n
      (nativeD5OriginalCechCochainsOnMorphism K (kernel.ι g) V n a) = 0 := by
  calc
    _ = nativeD5OriginalCechCochainsOnMorphism K (kernel.ι g ≫ g) V n a :=
      (nativeD5OriginalCechCochainsOnMorphism_comp K V (kernel.ι g) g n a).symm
    _ = nativeD5OriginalCechCochainsOnMorphism K (0 : kernel g ⟶ N) V n a := by
      rw [kernel.condition]
    _ = 0 := nativeD5OriginalCechCochainsOnMorphism_zero K V n a

theorem nativeD5OriginalCechCochain_degreeOneLift_correct
    (b : NativeD5OriginalCechSectionSlots K M V 1)
    (c : NativeD5OriginalCechSectionSlots K N V 1)
    (hb : nativeD5OriginalCechCochainsOnMorphism K g V 1 b = c)
    (a : NativeD5OriginalCechSectionSlots K (kernel g) V 1)
    (z : NativeD5OriginalCechSectionSlots K (kernel g) V 2)
    (hz : nativeD5OriginalCechCochainsOnMorphism K (kernel.ι g) V 2 z =
      nativeD5OriginalCechSectionDifferential K M V 1 b)
    (ha : nativeD5OriginalCechSectionDifferential K (kernel g) V 1 a = z) :
    ∃ b' : NativeD5OriginalCechSectionSlots K M V 1,
      nativeD5OriginalCechCochainsOnMorphism K g V 1 b' = c ∧
      nativeD5OriginalCechSectionDifferential K M V 1 b' = 0 := by
  let j := kernel.ι g
  let x := nativeD5OriginalCechCochainsOnMorphism K j V 1 a
  let q := nativeD5OriginalCechCochainsOnMorphism K g V 1
  let d := nativeD5OriginalCechSectionDifferential K M V 1
  have hx : q x = 0 := nativeD5OriginalCechCochainsOnMorphism_kernel_comp_zero K g V 1 a
  have hdx : d x = d b := by
    calc
      d x = nativeD5OriginalCechCochainsOnMorphism K j V 2
          (nativeD5OriginalCechSectionDifferential K (kernel g) V 1 a) :=
        (nativeD5OriginalCechCochainsOnMorphism_differential K j V 1 a).symm
      _ = nativeD5OriginalCechCochainsOnMorphism K j V 2 z :=
        congrArg (fun y : NativeD5OriginalCechSectionSlots K (kernel g) V 2 =>
          nativeD5OriginalCechCochainsOnMorphism K j V 2 y) ha
      _ = d b := hz
  refine ⟨b - x, ?_, ?_⟩
  · change q (b - x) = c
    rw [map_sub, hx, sub_zero]
    exact hb
  · change d (b - x) = 0
    rw [map_sub, hdx, sub_self]

#print axioms nativeD5OriginalCechCochainsOnMorphism_kernel_comp_zero
#print axioms nativeD5OriginalCechCochain_degreeOneLift_correct
end HigherReconstruction.D5ActualAffine
end
