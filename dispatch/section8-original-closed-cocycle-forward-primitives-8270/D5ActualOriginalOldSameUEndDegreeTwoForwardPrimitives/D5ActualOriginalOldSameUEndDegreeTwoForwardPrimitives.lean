import D5ActualModuleInjectiveCokernelColumn
import D5ActualOriginalCechSectionCoefficientMorphismLaws
import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualMeetEndModuleSheaf

/-! Find the two ordinary horizontal primitives for a closed cochain of
the same original End. Only horizontal exactness of the indicated rows
is used: this is not a construction of injective resolutions or RΓ. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoFirstArrowCompZero (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V n) :
    nativeD5OriginalCechCochainsOnMorphism K P.d₀ V n
      (nativeD5OriginalCechCochainsOnMorphism K P.1.f V n c) = 0 := by
  let E := nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)
  have h := congrArg (fun f : E ⟶ P.2.1.J =>
    nativeD5OriginalCechCochainsOnMorphism K f V n c) P.comp_d₀_zero
  exact ((nativeD5OriginalCechCochainsOnMorphism_comp K V P.1.f P.d₀ n c).symm.trans h).trans
    (nativeD5OriginalCechCochainsOnMorphism_zero K V n c)

theorem nativeD5OriginalOldSameUEnd_degreeTwoForwardPrimitives
    (c : NativeD5OriginalCechSectionSlots K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2)
    (hc : nativeD5OriginalCechSectionDifferential K
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) V 2 c = 0)
    (row₂ : Function.Exact (nativeD5OriginalCechSectionDifferential K P.1.J V 1)
      (nativeD5OriginalCechSectionDifferential K P.1.J V 2))
    (row₁ : Function.Exact (nativeD5OriginalCechSectionDifferential K P.2.1.J V 0)
      (nativeD5OriginalCechSectionDifferential K P.2.1.J V 1)) :
    ∃ (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
      (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0),
      nativeD5OriginalCechSectionDifferential K P.1.J V 1 b =
        nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c ∧
      nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
        nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b := by
  let x : NativeD5OriginalCechSectionSlots K P.1.J V 2 :=
    nativeD5OriginalCechCochainsOnMorphism K P.1.f V 2 c
  have hx : nativeD5OriginalCechSectionDifferential K P.1.J V 2 x = 0 :=
    nativeD5OriginalCechCochainsOnMorphism_closed K P.1.f V 2 c hc
  obtain ⟨b, hb⟩ := (row₂ x).mp hx
  let y : NativeD5OriginalCechSectionSlots K P.2.1.J V 1 :=
    nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b
  have hy : nativeD5OriginalCechSectionDifferential K P.2.1.J V 1 y = 0 := by
    calc
      _ = nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2
          (nativeD5OriginalCechSectionDifferential K P.1.J V 1 b) :=
        (nativeD5OriginalCechCochainsOnMorphism_differential K P.d₀ V 1 b).symm
      _ = nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 x :=
        congrArg (fun w : NativeD5OriginalCechSectionSlots K P.1.J V 2 =>
          nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 2 w) hb
      _ = _ := nativeD5OriginalOldSameUEnd_degreeTwoFirstArrowCompZero K U P V 2 c
  obtain ⟨a, ha⟩ := (row₁ y).mp hy
  exact ⟨b, a, hb, ha⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoFirstArrowCompZero
#print axioms nativeD5OriginalOldSameUEnd_degreeTwoForwardPrimitives
end HigherReconstruction.D5ActualAffine
end
