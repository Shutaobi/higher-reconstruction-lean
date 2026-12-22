import D5ActualModuleInjectiveCokernelColumn
import D5ActualOriginalCechSectionCoefficientMorphismLaws
import D5ActualOriginalCechAugmentationAllOpenCycles
import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualMeetEndModuleSheaf

/-! If an augmented vertical degree-two section is a boundary in the
actual original two-column read, it is already a vertical section
boundary. Horizontal exactness in degree one of the chosen I₀ is the
explicit input from Stacks 01EP; the correction and gluing below are
ordinary operations on the same original End column. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement

universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoAugmentation_boundary
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (z : chartSections V P.2.2.J)
    (rowExact : Function.Exact (nativeD5OriginalCechSectionDifferential K P.1.J V 0)
      (nativeD5OriginalCechSectionDifferential K P.1.J V 1))
    (hb : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b = 0)
    (ha : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b)
    (hz : nativeD5OriginalCechSectionAugmentation K P.2.2.J V z =
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a) :
    ∃ t : NativeD5OriginalCechSectionSlots K P.1.J V 0,
      ∃ s : chartSections V P.2.1.J,
        nativeD5OriginalCechSectionDifferential K P.1.J V 0 t = b ∧
        nativeD5OriginalCechSectionAugmentation K P.2.1.J V s =
          a - nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 0 t ∧
        (P.d₁.val.app (op V) s : chartSections V P.2.2.J) = z := by
  obtain ⟨t, ht⟩ := (rowExact b).mp hb
  let a' : NativeD5OriginalCechSectionSlots K P.2.1.J V 0 :=
    a - nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 0 t
  have hclosed : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a' = 0 := by
    let q := nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 0 t
    have hδ : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 q =
        nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b :=
      (nativeD5OriginalCechCochainsOnMorphism_differential K P.d₀ V 0 t).symm.trans
        (congrArg (fun x : NativeD5OriginalCechSectionSlots K P.1.J V 1 =>
          nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 x) ht)
    calc
      _ = nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a -
          nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 q :=
        map_sub (nativeD5OriginalCechSectionDifferential K P.2.1.J V 0) a q
      _ = nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b -
          nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b :=
        congrArg₂ (fun x y : NativeD5OriginalCechSectionSlots K P.2.1.J V 1 => x - y) ha hδ
      _ = 0 := sub_self _
  have hG : ∃! s : chartSections V P.2.1.J,
      nativeD5OriginalCechSectionAugmentation K P.2.1.J V s = a' :=
    nativeD5OriginalCechSectionAugmentation_preimageUnique K P.2.1.J V a' hclosed
  obtain ⟨s, hs, _⟩ := hG
  refine ⟨t, s, ht, hs, ?_⟩
  apply nativeD5OriginalCechSectionAugmentation_injective K P.2.2.J V
  calc
    _ = nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0
        (nativeD5OriginalCechSectionAugmentation K P.2.1.J V s) :=
      (nativeD5OriginalCechCochainsOnMorphism_augmentation K V P.d₁ s).symm
    _ = nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a' :=
      congrArg (fun x : NativeD5OriginalCechSectionSlots K P.2.1.J V 0 =>
        nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 x) hs
    _ = nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a -
        nativeD5OriginalCechCochainsOnMorphism K (P.d₀ ≫ P.d₁) V 0 t := by
      change nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0
        (a - nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 0 t) = _
      rw [map_sub, ← nativeD5OriginalCechCochainsOnMorphism_comp K V P.d₀ P.d₁ 0 t]
    _ = nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a := by
      rw [P.d₀_comp_d₁_zero, nativeD5OriginalCechCochainsOnMorphism_zero K V 0 t, sub_zero]
    _ = nativeD5OriginalCechSectionAugmentation K P.2.2.J V z := hz.symm

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoAugmentation_boundary
end HigherReconstruction.D5ActualAffine
end
