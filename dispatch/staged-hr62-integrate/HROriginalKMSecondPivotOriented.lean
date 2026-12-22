import HROriginalKMSecondPivotBands
import HROriginalKMSecondPivotLargeEquiv
import HROriginalKMSecondPivotLargeSquare

/-!
Every orientation of the original v-chart transition on a genuinely
common larger slot open. Even when the two names for the inverted slot
set are propositionally rather than definitionally equal, the same
faithful target read identifies every generator and every native
restriction. These are the exact transitions for the all-triples
`Scheme.GlueData` construction.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotOriented

open W4Universal UniversalResidual
open HROriginalSecondPivotBands HROriginalKMSecondPivotLargeEquiv HROriginalSecondPivotUnion
open HROriginalSecondPivotLargeSquare HROriginalSecondPivotMinDense
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem slotBand_forwards {r s : Fin 5} {J : Finset (Fin 4)} (h : r ≤ s)
    (hJ : slotBand r s ⊆ J) : changingSlots r s ⊆ J := by
  rw [slotBand_of_le _ _ h] at hJ
  exact hJ
private theorem slotBand_backwards {r s : Fin 5} {J : Finset (Fin 4)} (h : s ≤ r)
    (hJ : slotBand r s ⊆ J) : changingSlots s r ⊆ J := by
  rw [slotBand_symm r s, slotBand_of_le _ _ h] at hJ
  exact hJ

def originalOrientEquiv (r s : Fin 5) (J : Finset (Fin 4))
    (hJ : slotBand r s ⊆ J) : SwitchedPivot K r J ≃+* SwitchedPivot K s J :=
  if h : r ≤ s then
    originalLargeEquiv K r s h J (slotBand_forwards h hJ)
  else
    (originalLargeEquiv K s r (le_of_not_ge h) J (slotBand_backwards (le_of_not_ge h) hJ)).symm

theorem originalOrientEquiv_dense (r s : Fin 5) (J : Finset (Fin 4))
    (hJ : slotBand r s ⊆ J) (z : SwitchedPivot K r J) :
    localizedResidualSigma K s J (originalOrientEquiv K r s J hJ z) =
      localizedResidualSigma K r J z := by
  by_cases h : r ≤ s
  · rw [originalOrientEquiv, dif_pos h]
    exact originalLargeEquiv_dense K r s h J (slotBand_forwards h hJ) z
  · rw [originalOrientEquiv, dif_neg h]
    exact originalLargeEquiv_symm_dense K s r (le_of_not_ge h) J
      (slotBand_backwards (le_of_not_ge h) hJ) z

def originalOrientRead (r s : Fin 5) (J L : Finset (Fin 4))
    (hJ : slotBand r s ⊆ J) (h : J ⊆ L) : SwitchedPivot K r J →+* SwitchedPivot K s L :=
  (replaceSlotOpen K s J L h).comp (originalOrientEquiv K r s J hJ).toRingHom

theorem originalOrientRead_dense (r s : Fin 5) (J L : Finset (Fin 4))
    (hJ : slotBand r s ⊆ J) (h : J ⊆ L) (z : SwitchedPivot K r J) :
    localizedResidualSigma K s L (originalOrientRead K r s J L hJ h z) =
      localizedResidualSigma K r J z := by
  change localizedResidualSigma K s L
    (replaceSlotOpen K s J L h (originalOrientEquiv K r s J hJ z)) = _
  have e := DFunLike.congr_fun (pivotRestriction_dense K s J L h)
    (originalOrientEquiv K r s J hJ z)
  exact e.trans (originalOrientEquiv_dense K r s J hJ z)

theorem originalOrientRead_unique {r s : Fin 5} {J L : Finset (Fin 4)}
    (f g : SwitchedPivot K r J →+* SwitchedPivot K s L)
    (hf : ∀ z, localizedResidualSigma K s L (f z) = localizedResidualSigma K r J z)
    (hg : ∀ z, localizedResidualSigma K s L (g z) = localizedResidualSigma K r J z) :
    f = g := by
  apply RingHom.ext
  intro z
  exact localizedResidualSigma_injective K s L ((hf z).trans (hg z).symm)

theorem originalOrientRead_id (r : Fin 5) (J : Finset (Fin 4)) (hJ : slotBand r r ⊆ J) :
    originalOrientRead K r r J J hJ (fun _ h => h) = RingHom.id (SwitchedPivot K r J) := by
  apply originalOrientRead_unique K
  · exact originalOrientRead_dense K r r J J hJ (fun _ h => h)
  · intro z
    rfl

theorem originalOrientRead_agrees_min (r s : Fin 5) (h : r ≤ s)
    (hJ : slotBand r s ⊆ changingSlots r s) :
    originalOrientRead K r s (changingSlots r s) (changingSlots r s) hJ (fun _ h => h) =
      (originalSwitchedPivotTransition K r s h).toRingHom := by
  apply originalOrientRead_unique K
  · exact originalOrientRead_dense K r s (changingSlots r s) (changingSlots r s) hJ (fun _ h => h)
  · exact originalMinTransition_dense K r s h

#print axioms originalOrientEquiv_dense
#print axioms originalOrientRead_dense
#print axioms originalOrientRead_unique
#print axioms originalOrientRead_id
#print axioms originalOrientRead_agrees_min

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotOriented
