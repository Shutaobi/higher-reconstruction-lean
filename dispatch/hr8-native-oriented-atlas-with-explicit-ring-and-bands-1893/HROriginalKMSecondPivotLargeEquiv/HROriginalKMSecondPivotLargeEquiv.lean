import HROriginalKMSecondPivotLargeDense
import HROriginalKMSecondPivotPartialInvolution

/-!
The larger marked overlap transition is not merely a homomorphism. It
is an equivalence of the actual localized cuts, with the inverse fixing
the very same faithful map into the old dense graph.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMSecondPivotLargeEquiv

open W4Universal UniversalResidual
open HROriginalSecondPivotLargeDense HROriginalKMPartialInvolution
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalOldPivotAlgebra (r : Fin 5) (J : Finset (Fin 4)) :
    Algebra (OldVChart K) (SwitchedPivot K r J) := (universalSwitchedOldBase K r J).toAlgebra
variable (r s : Fin 5) (hrs : r ≤ s) (J : Finset (Fin 4))
variable (hJ : changingSlots r s ⊆ J)

theorem originalLargeTransition_bijective :
    Function.Bijective (commonPivotTransitionAlg K r s hrs J hJ) := by
  constructor
  · intro a b h
    apply localizedResidualSigma_injective K r J
    rw [← originalLargeTransition_dense K r s hrs J hJ a,
      ← originalLargeTransition_dense K r s hrs J hJ b, h]
  · intro b
    obtain ⟨a, ha⟩ := localizedAmbientPivotRead_surj K s J b
    refine ⟨localizedAmbientPivotRead K r J (partialAmbientSwitch K J (changingSlots r s) a), ?_⟩
    rw [originalLargeTransition_on_ambient, originalPartialSwitch_involution_apply K J
      (changingSlots r s) hJ, ha]

def originalLargeEquiv : SwitchedPivot K r J ≃+* SwitchedPivot K s J :=
  RingEquiv.ofBijective (commonPivotTransitionAlg K r s hrs J hJ).toRingHom
    (originalLargeTransition_bijective K r s hrs J hJ)

theorem originalLargeEquiv_dense (z : SwitchedPivot K r J) :
    localizedResidualSigma K s J (originalLargeEquiv K r s hrs J hJ z) =
      localizedResidualSigma K r J z :=
  originalLargeTransition_dense K r s hrs J hJ z

theorem originalLargeEquiv_symm_dense (z : SwitchedPivot K s J) :
    localizedResidualSigma K r J ((originalLargeEquiv K r s hrs J hJ).symm z) =
      localizedResidualSigma K s J z := by
  have h := (originalLargeEquiv_dense K r s hrs J hJ ((originalLargeEquiv K r s hrs J hJ).symm z)).symm
  rw [RingEquiv.apply_symm_apply] at h
  exact h

#print axioms originalLargeTransition_bijective
#print axioms originalLargeEquiv_dense
#print axioms originalLargeEquiv_symm_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMSecondPivotLargeEquiv
