import D5ActualOriginalOldTransportQuotientSections

/-! The old opens are precisely the inverse opens of the two
actual original comparison isomorphisms. Both identities use
the same complement-free maps as the old quotient read. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]

local notation "e₀" => NativeD5NamedOldGraphInput.independentIso (nativeD5IndependentOldActualGraphInput K)
local notation "e₁" => nativeToIndependentOldRawIso K

def nativeD5OriginalNativeOpenOfOld (W : (independentOldRawScheme K).Opens) :
    (literalSixChartScheme K).Opens :=
  (e₁).hom ⁻¹ᵁ ((e₀).hom ⁻¹ᵁ W)

theorem nativeD5OriginalOldOpenOfNative_nativeOpenOfOld
    (W : (independentOldRawScheme K).Opens) :
    nativeD5OriginalOldOpenOfNative K (nativeD5OriginalNativeOpenOfOld K W) = W := by
  change (e₀).inv ⁻¹ᵁ ((e₁).inv ⁻¹ᵁ ((e₁).hom ⁻¹ᵁ ((e₀).hom ⁻¹ᵁ W))) = W
  rw [nativeActualIso_doublePreimage e₁, nativeActualIso_doublePreimage e₀]

theorem nativeD5OriginalNativeOpenOfOld_oldOpenOfNative
    (V : (literalSixChartScheme K).Opens) :
    nativeD5OriginalNativeOpenOfOld K (nativeD5OriginalOldOpenOfNative K V) = V := by
  change (e₁).hom ⁻¹ᵁ ((e₀).hom ⁻¹ᵁ ((e₀).inv ⁻¹ᵁ ((e₁).inv ⁻¹ᵁ V))) = V
  have h₀ : (e₀).hom ⁻¹ᵁ ((e₀).inv ⁻¹ᵁ ((e₁).inv ⁻¹ᵁ V)) = (e₁).inv ⁻¹ᵁ V :=
    nativeActualIso_doublePreimage (e₀).symm ((e₁).inv ⁻¹ᵁ V)
  have h₁ : (e₁).hom ⁻¹ᵁ ((e₁).inv ⁻¹ᵁ V) = V :=
    nativeActualIso_doublePreimage (e₁).symm V
  exact (congrArg (fun W => (e₁).hom ⁻¹ᵁ W) h₀).trans h₁

theorem nativeD5OriginalNativeOpenOfOld_mono :
    Monotone (nativeD5OriginalNativeOpenOfOld K) := by
  intro W V h x hx
  exact h hx

#print axioms nativeD5OriginalOldOpenOfNative_nativeOpenOfOld
#print axioms nativeD5OriginalNativeOpenOfOld_oldOpenOfNative
#print axioms nativeD5OriginalNativeOpenOfOld_mono
end HigherReconstruction.D5ActualAffine
end
