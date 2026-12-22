import D5ActualOriginalOldSameUOrderedTopSlotsDifferential
import D5ActualOriginalChosenMeetRetractsStacksInput

/-! A genuine old-U signed primitive transports to the literal source
slot of the finite-evaluation argument. The hypothesis concerns the
actual old chain, not H¹(End(T₀)) or a derived-comparison axiom. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U

theorem nativeD5OriginalOldSameUOrdered_sourceOne_of_oldPrimitive
    (old : ∀ z : NativeD5OriginalOldSameUOrderedSlots K U 1,
      nativeD5OriginalOldSameUOrderedDifferential K U 1 z = 0 →
        ∃ b : NativeD5OriginalOldSameUOrderedSlots K U 0,
          nativeD5OriginalOldSameUOrderedDifferential K U 0 b = z)
    (z : NativeD5OriginalCechSectionSlots K T₀ ⊤ 1)
    (hz : nativeD5OriginalCechSectionDifferential K T₀ ⊤ 1 z = 0) :
    ∃ b : NativeD5OriginalCechSectionSlots K T₀ ⊤ 0,
      nativeD5OriginalCechSectionDifferential K T₀ ⊤ 0 b = z := by
  let e₀ := nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv K U 0
  let e₁ := nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv K U 1
  let e₂ := nativeD5OriginalOldSameUOrderedTopSlotsAddEquiv K U 2
  have closed : nativeD5OriginalOldSameUOrderedDifferential K U 1 (e₁ z) = 0 := by
    calc
      _ = e₂ (nativeD5OriginalCechSectionDifferential K T₀ ⊤ 1 z) :=
        (nativeD5OriginalOldSameUOrderedTopSlots_differential K U 1 z).symm
      _ = e₂ 0 := congrArg e₂ hz
      _ = 0 := map_zero e₂
  obtain ⟨b, hb⟩ := old (e₁ z) closed
  refine ⟨e₀.symm b, e₁.injective ?_⟩
  calc
    _ = nativeD5OriginalOldSameUOrderedDifferential K U 0 (e₀ (e₀.symm b)) :=
      nativeD5OriginalOldSameUOrderedTopSlots_differential K U 0 (e₀.symm b)
    _ = nativeD5OriginalOldSameUOrderedDifferential K U 0 b :=
      congrArg (nativeD5OriginalOldSameUOrderedDifferential K U 0) (e₀.apply_symm_apply b)
    _ = _ := hb

#print axioms nativeD5OriginalOldSameUOrdered_sourceOne_of_oldPrimitive
end HigherReconstruction.D5ActualAffine
end
