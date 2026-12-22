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
private theorem degreeTwoBoundary_map_sub_eq_left
    {A B : Type*} [AddGroup A] [AddGroup B]
    (f : A →+ B) (a x : A) (hx : f x = 0) : f (a - x) = f a :=
  (map_sub f a x).trans
    ((congrArg (fun y : B => f a - y) hx).trans (sub_zero (f a)))

private theorem degreeTwoBoundary_comp_zero_read
    (K : Type u) [Field K] [CharZero K]
    (V : (literalSixChartScheme K).Opens)
    {M N Q : (literalSixChartScheme K).Modules}
    (d : M ⟶ N) (e : N ⟶ Q) (h : d ≫ e = 0)
    (t : NativeD5OriginalCechSectionSlots K M V 0) :
    nativeD5OriginalCechCochainsOnMorphism K e V 0
      (nativeD5OriginalCechCochainsOnMorphism K d V 0 t) = 0 := by
  have hz : nativeD5OriginalCechCochainsOnMorphism K (d ≫ e) V 0 t =
      nativeD5OriginalCechCochainsOnMorphism K (0 : M ⟶ Q) V 0 t :=
    congrArg (fun f : M ⟶ Q => nativeD5OriginalCechCochainsOnMorphism K f V 0 t) h
  exact ((nativeD5OriginalCechCochainsOnMorphism_comp K V d e 0 t).symm.trans hz).trans
    (nativeD5OriginalCechCochainsOnMorphism_zero K V 0 t)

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
  have hcomp : nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0
      (nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 0 t) = 0 :=
    degreeTwoBoundary_comp_zero_read K V P.d₀ P.d₁ P.d₀_comp_d₁_zero t
  have htail : nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a' =
      nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a :=
    degreeTwoBoundary_map_sub_eq_left (nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0) a
      (nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 0 t) hcomp
  refine ⟨t, s, ht, hs, ?_⟩
  apply nativeD5OriginalCechSectionAugmentation_injective K P.2.2.J V
  calc
    _ = nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0
        (nativeD5OriginalCechSectionAugmentation K P.2.1.J V s) :=
      (nativeD5OriginalCechCochainsOnMorphism_augmentation K V P.d₁ s).symm
    _ = nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a' :=
      congrArg (fun x : NativeD5OriginalCechSectionSlots K P.2.1.J V 0 =>
        nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 x) hs
    _ = nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a := htail
    _ = nativeD5OriginalCechSectionAugmentation K P.2.2.J V z := hz.symm

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoAugmentation_boundary
end HigherReconstruction.D5ActualAffine
end
