import HROriginalKMSecondPivotMinDense
import HROriginalKMSecondPivotLargeDense
import HROriginalKMSecondPivotUnion

/-!
The actual min-pair Spec transition, restricted by the native open
arrows `restrictArrow`, is the canonical graph transition on the larger
marked slot open. Equality of the entire ring homomorphisms follows
from the verified injection into the *same* old dense graph.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotLargeSquare

open W4Universal UniversalResidual
open HROriginalSecondPivotUnion HROriginalSecondPivotMinDense HROriginalSecondPivotLargeDense
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalOldPivotAlgebra (r : Fin 5) (J : Finset (Fin 4)) :
    Algebra (OldVChart K) (SwitchedPivot K r J) := (universalSwitchedOldBase K r J).toAlgebra

theorem pivotRestriction_dense (r : Fin 5) (J L : Finset (Fin 4)) (h : J ⊆ L) :
    (localizedResidualSigma K r L).comp (replaceSlotOpen K r J L h) = localizedResidualSigma K r J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (pivotSwitchDenominator K r J))
  apply RingHom.ext
  intro a
  change localizedResidualSigma K r L (replaceSlotOpen K r J L h (openSwitchedPivot K r J a)) =
    localizedResidualSigma K r J (openSwitchedPivot K r J a)
  rw [replaceSlotOpen_read, localizedResidualSigma_read, localizedResidualSigma_read]

theorem nativeOriginalLargeSlot_restrict (r s : Fin 5) (hrs : r ≤ s) (L : Finset (Fin 4))
    (hL : changingSlots r s ⊆ L) :
    (commonPivotTransitionAlg K r s hrs L hL).toRingHom.comp
      (replaceSlotOpen K r (changingSlots r s) L hL) =
    (replaceSlotOpen K s (changingSlots r s) L hL).comp
      (originalSwitchedPivotTransition K r s hrs).toRingHom := by
  let J := changingSlots r s
  apply RingHom.ext
  intro z
  apply localizedResidualSigma_injective K s L
  change localizedResidualSigma K s L
    (commonPivotTransitionAlg K r s hrs L hL (replaceSlotOpen K r J L hL z)) =
      localizedResidualSigma K s L
        (replaceSlotOpen K s J L hL (originalSwitchedPivotTransition K r s hrs z))
  have hR : localizedResidualSigma K r L (replaceSlotOpen K r J L hL z) =
      localizedResidualSigma K r J z :=
    DFunLike.congr_fun (pivotRestriction_dense K r J L hL) z
  have hS : localizedResidualSigma K s L
      (replaceSlotOpen K s J L hL (originalSwitchedPivotTransition K r s hrs z)) =
      localizedResidualSigma K s J (originalSwitchedPivotTransition K r s hrs z) :=
    DFunLike.congr_fun (pivotRestriction_dense K s J L hL) _
  rw [originalLargeTransition_dense, hR, hS, originalMinTransition_dense]

theorem nativeOriginalLargeSlot_spec (r s : Fin 5) (hrs : r ≤ s) (L : Finset (Fin 4))
    (hL : changingSlots r s ⊆ L) :
    restrictArrow K s (changingSlots r s) L hL ≫
      Spec.map (CommRingCat.ofHom (originalSwitchedPivotTransition K r s hrs).toRingHom) =
    Spec.map (CommRingCat.ofHom (commonPivotTransitionAlg K r s hrs L hL).toRingHom) ≫
      restrictArrow K r (changingSlots r s) L hL := by
  simp only [restrictArrow, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    nativeOriginalLargeSlot_restrict K r s hrs L hL]

#print axioms pivotRestriction_dense
#print axioms nativeOriginalLargeSlot_restrict
#print axioms nativeOriginalLargeSlot_spec

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotLargeSquare
