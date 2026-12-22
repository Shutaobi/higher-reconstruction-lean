import D5GeoKMOriginalResidualGraphPivotOverlap

/-! The identification of the actual graph overlap with its pivot
localization on the literal quotient map, and transport of the graph
transition to the localized original pivots over the *same* old chart. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal UniversalResidual
variable (K : Type u) [Field K] [CharZero K]

abbrev ActualOverlapQuot (r : Fin 5) (J : Finset (Fin 4)) :=
  AmbientOverlap K J ⧸ RingHom.ker (localizedGraphGamma K r J)

def actualOverlapQuotRead (r : Fin 5) (J : Finset (Fin 4)) :
    ActualOverlapQuot K r J →+* SwitchedPivot K r J :=
  Ideal.Quotient.lift (RingHom.ker (localizedGraphGamma K r J))
    (localizedAmbientPivotRead K r J) (fun a h => RingHom.mem_ker.mp (by
      rw [← localizedGraphGamma_kernel_pivot K r J]
      exact h))

theorem actualOverlapQuotRead_mk (r : Fin 5) (J : Finset (Fin 4)) (a : AmbientOverlap K J) :
    actualOverlapQuotRead K r J (Ideal.Quotient.mk (RingHom.ker (localizedGraphGamma K r J)) a) =
      localizedAmbientPivotRead K r J a := by
  simp only [actualOverlapQuotRead, Ideal.Quotient.lift_mk]

private theorem actualOverlapQuotRead_injective (r : Fin 5) (J : Finset (Fin 4)) :
    Function.Injective (actualOverlapQuotRead K r J) := by
  intro a b hab
  let I := RingHom.ker (localizedGraphGamma K r J)
  have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨y, rfl⟩ := hsurj b
  change actualOverlapQuotRead K r J (Ideal.Quotient.mk I x) =
    actualOverlapQuotRead K r J (Ideal.Quotient.mk I y) at hab
  rw [actualOverlapQuotRead_mk, actualOverlapQuotRead_mk] at hab
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change x - y ∈ RingHom.ker (localizedGraphGamma K r J)
  rw [localizedGraphGamma_kernel_pivot]
  apply RingHom.mem_ker.mpr
  rw [map_sub, hab, sub_self]

private theorem actualOverlapQuotRead_surjective (r : Fin 5) (J : Finset (Fin 4)) :
    Function.Surjective (actualOverlapQuotRead K r J) := by
  intro b
  obtain ⟨a, ha⟩ := localizedAmbientPivotRead_surj K r J b
  refine ⟨Ideal.Quotient.mk (RingHom.ker (localizedGraphGamma K r J)) a, ?_⟩
  rw [actualOverlapQuotRead_mk, ha]

def actualOverlapQuotReadEquiv (r : Fin 5) (J : Finset (Fin 4)) :
    ActualOverlapQuot K r J ≃+* SwitchedPivot K r J :=
  RingEquiv.ofBijective (actualOverlapQuotRead K r J)
    ⟨actualOverlapQuotRead_injective K r J, actualOverlapQuotRead_surjective K r J⟩
theorem actualOverlapQuotReadEquiv_mk (r : Fin 5) (J : Finset (Fin 4)) (a : AmbientOverlap K J) :
    actualOverlapQuotReadEquiv K r J
      (Ideal.Quotient.mk (RingHom.ker (localizedGraphGamma K r J)) a) =
        localizedAmbientPivotRead K r J a :=
  actualOverlapQuotRead_mk K r J a

def universalSwitchedOldBase (r : Fin 5) (J : Finset (Fin 4)) : OldVChart K →+* SwitchedPivot K r J :=
  (openSwitchedPivot K r J).comp (oldToResidual K r)

variable (r s : Fin 5) (hrs : r ≤ s)

theorem leftGraphQuotRead_old (a : OldVChart K) :
    actualOverlapQuotReadEquiv K r (changingSlots r s) (leftGraphOldBase K r s a) =
      universalSwitchedOldBase K r (changingSlots r s) a := by
  change actualOverlapQuotReadEquiv K r (changingSlots r s)
    (Ideal.Quotient.mk (leftGraphIdeal K r s) (ambientOpen K (changingSlots r s) (MvPolynomial.C a))) =
      openSwitchedPivot K r (changingSlots r s) (oldToResidual K r a)
  rw [actualOverlapQuotReadEquiv_mk, localizedAmbientPivotRead_on_base, ambientResidualRead_C]

theorem rightGraphQuotRead_old (a : OldVChart K) :
    actualOverlapQuotReadEquiv K s (changingSlots r s) (rightGraphOldBase K r s a) =
      universalSwitchedOldBase K s (changingSlots r s) a := by
  change actualOverlapQuotReadEquiv K s (changingSlots r s)
    (Ideal.Quotient.mk (rightGraphIdeal K r s) (ambientOpen K (changingSlots r s) (MvPolynomial.C a))) =
      openSwitchedPivot K s (changingSlots r s) (oldToResidual K s a)
  rw [actualOverlapQuotReadEquiv_mk, localizedAmbientPivotRead_on_base, ambientResidualRead_C]

def originalSwitchedPivotTransition :
    SwitchedPivot K r (changingSlots r s) ≃+* SwitchedPivot K s (changingSlots r s) :=
  ((actualOverlapQuotReadEquiv K r (changingSlots r s)).symm.trans
    (originalGraphOverlapTransition K r s hrs)).trans
      (actualOverlapQuotReadEquiv K s (changingSlots r s))

theorem originalSwitchedPivotTransition_old (a : OldVChart K) :
    originalSwitchedPivotTransition K r s hrs (universalSwitchedOldBase K r (changingSlots r s) a) =
      universalSwitchedOldBase K s (changingSlots r s) a := by
  change actualOverlapQuotReadEquiv K s (changingSlots r s)
    (originalGraphOverlapTransition K r s hrs ((actualOverlapQuotReadEquiv K r (changingSlots r s)).symm
      (universalSwitchedOldBase K r (changingSlots r s) a))) = _
  rw [← leftGraphQuotRead_old K r s a, RingEquiv.symm_apply_apply]
  have h := DFunLike.congr_fun (originalGraphOverlapTransition_old K r s hrs) a
  change originalGraphOverlapTransition K r s hrs (leftGraphOldBase K r s a) =
    rightGraphOldBase K r s a at h
  rw [h, rightGraphQuotRead_old]

local instance switchedPivotOldAlg (r : Fin 5) (J : Finset (Fin 4)) :
    Algebra (OldVChart K) (SwitchedPivot K r J) := (universalSwitchedOldBase K r J).toAlgebra

def originalSwitchedPivotTransitionAlg :
    SwitchedPivot K r (changingSlots r s) ≃ₐ[OldVChart K] SwitchedPivot K s (changingSlots r s) where
  toRingEquiv := originalSwitchedPivotTransition K r s hrs
  commutes' a := originalSwitchedPivotTransition_old K r s hrs a

#print axioms actualOverlapQuotReadEquiv_mk
#print axioms leftGraphQuotRead_old
#print axioms rightGraphQuotRead_old
#print axioms originalSwitchedPivotTransition_old
#print axioms originalSwitchedPivotTransitionAlg

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
