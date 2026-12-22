import D5ActualOriginalOldSameUFunctionalTransportRead
import D5ActualTransportIsoFrameRestrictions

/-! The very same old U and its chosen transported T₀ have the same
ordinary section restriction on the two inverse opens. This is the
coefficient arrow needed to move a named old-U cohomology input to the
original six-cover, prior to any Čech/derived comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalOldSameUOldWindow_mono
    {V W : (literalSixChartScheme K).Opens} (h : V ≤ W) :
    nativeD5OriginalOldSameUOldWindow K V ≤ nativeD5OriginalOldSameUOldWindow K W := by
  intro x hx
  exact h hx

theorem nativeD5OriginalOldSameUSections_restrict
    (U : (independentOldRawScheme K).Modules)
    {V W : (literalSixChartScheme K).Opens} (h : V ≤ W)
    (x : chartSections W ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) :
    (nativeActualSectionsRestriction W V h
      ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U) x :
        chartSections (nativeD5OriginalOldSameUOldWindow K V) U) =
      nativeActualSectionsRestriction (nativeD5OriginalOldSameUOldWindow K W)
        (nativeD5OriginalOldSameUOldWindow K V)
        (nativeD5OriginalOldSameUOldWindow_mono K h) U
        (x : chartSections (nativeD5OriginalOldSameUOldWindow K W) U) := by
  let e₁ := (nativeD5IndependentOldActualGraphInput K).independentIso
  let e₂ := nativeToIndependentOldRawIso K
  let W₂ := e₂.inv ⁻¹ᵁ W
  let V₂ := e₂.inv ⁻¹ᵁ V
  let h₂ : V₂ ≤ W₂ := fun _ hx => h hx
  let h₁ : e₁.inv ⁻¹ᵁ V₂ ≤ e₁.inv ⁻¹ᵁ W₂ := nativeD5OriginalOldSameUOldWindow_mono K h
  let U₂ := (nativeActualBundleTransportAlongIso e₁).obj U
  let x₂ : chartSections W₂ U₂ := x
  let x₁ : chartSections (e₁.inv ⁻¹ᵁ W₂) U := x₂
  have a := nativeActualBundleTransportSections_restrict e₂ U₂ h h₂ x₂
  have b := nativeActualBundleTransportSections_restrict e₁ U h₂ h₁ x₁
  exact a.trans b

#print axioms nativeD5OriginalOldSameUOldWindow_mono
#print axioms nativeD5OriginalOldSameUSections_restrict
end HigherReconstruction.D5ActualAffine
end
