import D5ActualOriginalOldSameUEndDegreeTwoAugmentationBoundary
import D5ActualModuleMonoSectionInjectivity

/-! Detect a boundary before embedding the actual Q₂ into I₂. The
same original augmented rows and the literal section injection of m₂
give exactly a preimage through Γq₁. -/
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

theorem nativeD5OriginalOldSameUEnd_degreeTwoQ2Boundary
    (b : NativeD5OriginalCechSectionSlots K P.1.J V 1)
    (a : NativeD5OriginalCechSectionSlots K P.2.1.J V 0)
    (z : chartSections V (cokernel P.2.1.f))
    (rowExact : Function.Exact (nativeD5OriginalCechSectionDifferential K P.1.J V 0)
      (nativeD5OriginalCechSectionDifferential K P.1.J V 1))
    (hb : nativeD5OriginalCechSectionDifferential K P.1.J V 1 b = 0)
    (ha : nativeD5OriginalCechSectionDifferential K P.2.1.J V 0 a =
      nativeD5OriginalCechCochainsOnMorphism K P.d₀ V 1 b)
    (hz : nativeD5OriginalCechSectionAugmentation K P.2.2.J V
      (P.2.2.f.val.app (op V) z) =
        nativeD5OriginalCechCochainsOnMorphism K P.d₁ V 0 a) :
    ∃ s : chartSections V P.2.1.J,
      ((cokernel.π P.2.1.f).val.app (op V) s : chartSections V (cokernel P.2.1.f)) = z := by
  let m : cokernel P.2.1.f ⟶ P.2.2.J := P.2.2.f
  letI : Mono m := P.2.2.mono
  obtain ⟨_, s, _, _, hs⟩ :=
    nativeD5OriginalOldSameUEnd_degreeTwoAugmentation_boundary K U P V b a
      (m.val.app (op V) z) rowExact hb ha hz
  refine ⟨s, (nativeActualModuleMono_sectionInjective m (op V)) ?_⟩
  change (P.d₁.val.app (op V) s : chartSections V P.2.2.J) = m.val.app (op V) z
  exact hs

#print axioms nativeD5OriginalOldSameUEnd_degreeTwoQ2Boundary
end HigherReconstruction.D5ActualAffine
end
