import D5ActualOriginalOldSameUEndDegreeTwoCokernel
import D5ActualOriginalCechCokernelFromLocalSections
import D5ActualOriginalCechCokernelDegreeOneClosed

/-! From a section of the literal second cokernel, lift on original
singletons to I₁ and on original pairs to I₀. The two local section
surjectivities are explicit inputs. This constructs the reverse
primitive data; it asserts no cohomology comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement

universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (P : NativeActualModuleInjectiveCokernelColumn
  (nativeActualMeetEndModuleSheaf
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)))
variable (V : (literalSixChartScheme K).Opens)

theorem nativeD5OriginalOldSameUEnd_degreeTwoPairLift
    (v : NativeD5OriginalCechSectionSlots K (cokernel P.1.f) V 1)
    (hv : nativeD5OriginalCechSectionDifferential K (cokernel P.1.f) V 1 v = 0)
    (pairs : ∀ s : Intersection 6 1,
      let W := nativeD5OriginalCechWindow K V s.val
      Function.Surjective
        (fun y : chartSections W P.1.J => (cokernel.π P.1.f).val.app (op W) y)) :
    ∃ b : NativeD5OriginalCechSectionSlots K P.1.J V 1,
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 1 b = v ∧
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 2
        (nativeD5OriginalCechSectionDifferential K P.1.J V 1 b) = 0 := by
  have lift (s : Intersection 6 1) :
      ∃ y : NativeD5OriginalCechSectionCoefficient K P.1.J V s.val,
        nativeD5OriginalCechCoefficientOnMorphism K (cokernel.π P.1.f) V s.val y = v s := by
    obtain ⟨y, hy⟩ := pairs s (v s)
    exact ⟨y, (nativeD5OriginalCechCoefficientOnMorphism_read K (cokernel.π P.1.f)
      V s.val y).trans hy⟩
  choose b h using lift
  have hb : nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 1 b = v :=
    funext h
  refine ⟨b, hb, ?_⟩
  rw [nativeD5OriginalCechCochainsOnMorphism_differential, hb]
  exact hv

theorem nativeD5OriginalOldSameUEnd_degreeTwoReversePrimitives
    (z₂ : chartSections V (cokernel P.2.1.f))
    (singletons : ∀ s : Intersection 6 0,
      let W := nativeD5OriginalCechWindow K V s.val
      Function.Surjective
        (fun y : chartSections W P.2.1.J => (cokernel.π P.2.1.f).val.app (op W) y))
    (pairs : ∀ s : Intersection 6 1,
      let W := nativeD5OriginalCechWindow K V s.val
      Function.Surjective
        (fun y : chartSections W P.1.J => (cokernel.π P.1.f).val.app (op W) y)) :
    ∃ (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
      (b : NativeD5OriginalCechSectionSlots K P.1.J V 1),
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.2.1.f) V 0 a =
        nativeD5OriginalCechSectionAugmentation K (cokernel P.2.1.f) V z₂ ∧
      nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
        nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b ∧
      nativeD5OriginalCechCochainsOnMorphism K (cokernel.π P.1.f) V 2
        (nativeD5OriginalCechSectionDifferential K P.1.J V 1 b) = 0 := by
  have hA := nativeD5OriginalCechCokernelSingletonLifts_of_localSections
    K P.2.1.f V z₂ singletons
  obtain ⟨a, ha⟩ := hA
  letI : Mono P.2.1.f := P.2.1.mono
  have hV := nativeD5OriginalCechCokernelSingletonLifts_closedDegreeOne K P.2.1.f V z₂ a ha
  obtain ⟨v, hm, hv⟩ := hV
  have hB := nativeD5OriginalOldSameUEnd_degreeTwoPairLift K U P V v hv pairs
  obtain ⟨b, hq, hk⟩ := hB
  have hread := nativeD5OriginalOldSameUEnd_degreeTwoFirstCokernel_verticalRead K U P V b
  rw [hq] at hread
  exact ⟨a, b, ha, hm.symm.trans hread, hk⟩

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoPairLift
#print axioms nativeD5OriginalOldSameUEnd_degreeTwoReversePrimitives
end HigherReconstruction.D5ActualAffine
end
