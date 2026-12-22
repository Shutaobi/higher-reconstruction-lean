import D5ActualOriginalOldTransportOpenInverse
import D5ActualOriginalFirstOrderedAtlas

/-! The old inverse opens of the original six anchors cover
the same old resolution. This is only the actual given cover
transported through the two specified original isomorphisms. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

local notation "e₀" => NativeD5NamedOldGraphInput.independentIso (nativeD5IndependentOldActualGraphInput K)
local notation "e₁" => nativeToIndependentOldRawIso K

theorem nativeD5OriginalOldTransportAnchorCover (x : independentOldRawScheme K) :
    ∃ a : Fin 6, x ∈ nativeD5OriginalOldOpenOfNative K (nativeD5OriginalSixOrderedAtlas K a) := by
  let y : literalSixChartScheme K := (e₁).inv.base ((e₀).inv.base x)
  have hy : y ∈ ⨆ a : Fin 6, nativeD5OriginalSixOrderedAtlas K a := by
    simp only [nativeD5OriginalSixOrderedAtlas_cover K, TopologicalSpace.Opens.mem_top]
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨a, ha⟩

#print axioms nativeD5OriginalOldTransportAnchorCover
end HigherReconstruction.D5ActualAffine
end
