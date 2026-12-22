import D5GeoKMOriginalResidualAmbientPivotLocalization
import D5GeoKMOriginalResidualGraphOverlapQuotients

/-! Actual affine graph overlap kernel equals the kernel of the localized
original pivot-reading, because the latter still embeds in the *same*
old dense graph. Thus its quotient is the correct localization of the
pivot chart, not an abstract isomorphic ring or a smaller smooth open. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
universe u
open W4Universal UniversalResidual
variable (K : Type u) [Field K] [CharZero K]

private theorem localizedGamma_on_old_ambient (r : Fin 5) (J : Finset (Fin 4)) (a : Ambient K) :
    localizedGraphGamma K r J (ambientOpen K J a) = ambientResidualActualGamma K r a := by
  simp only [localizedGraphGamma, ambientOpen, IsLocalization.Away.lift_eq]

private theorem sigmaDen_unit (r : Fin 5) (J : Finset (Fin 4)) :
    IsUnit (residualDenseSigma K r (pivotSwitchDenominator K r J)) := by
  have h := (IsLocalization.Away.algebraMap_isUnit (S := AmbientOverlap K J)
    (switchDenominator K J)).map (localizedGraphGamma K r J)
  change IsUnit (localizedGraphGamma K r J (ambientOpen K J (switchDenominator K J))) at h
  rw [localizedGamma_on_old_ambient, ambientResidual_dense_factorization] at h
  exact h

def localizedResidualSigma (r : Fin 5) (J : Finset (Fin 4)) :
    SwitchedPivot K r J →+* OldVDense K :=
  IsLocalization.Away.lift (S := SwitchedPivot K r J) (g := residualDenseSigma K r)
    (pivotSwitchDenominator K r J) (sigmaDen_unit K r J)

theorem localizedResidualSigma_read (r : Fin 5) (J : Finset (Fin 4)) (a : EAt K r) :
    localizedResidualSigma K r J (openSwitchedPivot K r J a) = residualDenseSigma K r a :=
  IsLocalization.Away.lift_eq (S := SwitchedPivot K r J) (g := residualDenseSigma K r)
    (pivotSwitchDenominator K r J) (sigmaDen_unit K r J) a

theorem localizedResidualSigma_injective (r : Fin 5) (J : Finset (Fin 4)) :
    Function.Injective (localizedResidualSigma K r J) := by
  refine (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (pivotSwitchDenominator K r J)) (localizedResidualSigma K r J)).mpr ?_
  intro a b
  constructor
  · exact congrArg (localizedResidualSigma K r J)
  · intro h
    change localizedResidualSigma K r J (openSwitchedPivot K r J a) =
      localizedResidualSigma K r J (openSwitchedPivot K r J b) at h
    rw [localizedResidualSigma_read, localizedResidualSigma_read] at h
    exact congrArg (openSwitchedPivot K r J) (residualDenseSigma_injective K r h)

theorem localizedGraphGamma_factor_pivot (r : Fin 5) (J : Finset (Fin 4)) :
    localizedGraphGamma K r J =
      (localizedResidualSigma K r J).comp (localizedAmbientPivotRead K r J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply RingHom.ext
  intro a
  change localizedGraphGamma K r J (ambientOpen K J a) =
    localizedResidualSigma K r J (localizedAmbientPivotRead K r J (ambientOpen K J a))
  rw [localizedGamma_on_old_ambient, localizedAmbientPivotRead_on_base,
    localizedResidualSigma_read, ambientResidual_dense_factorization]
  rfl

theorem localizedGraphGamma_kernel_pivot (r : Fin 5) (J : Finset (Fin 4)) :
    RingHom.ker (localizedGraphGamma K r J) = RingHom.ker (localizedAmbientPivotRead K r J) := by
  refine le_antisymm ?_ ?_
  · intro a ha
    apply RingHom.mem_ker.mpr
    apply localizedResidualSigma_injective K r J
    have h := RingHom.mem_ker.mp ha
    rw [localizedGraphGamma_factor_pivot] at h
    change localizedResidualSigma K r J (localizedAmbientPivotRead K r J a) = 0 at h
    simpa only [map_zero] using h
  · intro a ha
    apply RingHom.mem_ker.mpr
    rw [localizedGraphGamma_factor_pivot]
    change localizedResidualSigma K r J (localizedAmbientPivotRead K r J a) = 0
    rw [RingHom.mem_ker.mp ha, map_zero]

def actualGraphOverlap_is_switchedChart (r : Fin 5) (J : Finset (Fin 4)) :
    AmbientOverlap K J ⧸ RingHom.ker (localizedGraphGamma K r J) ≃+* SwitchedPivot K r J := by
  rw [localizedGraphGamma_kernel_pivot]
  exact (localizedAmbientPivotRead K r J).quotientKerEquivOfSurjective
    (localizedAmbientPivotRead_surj K r J)

#print axioms localizedResidualSigma_read
#print axioms localizedResidualSigma_injective
#print axioms localizedGraphGamma_factor_pivot
#print axioms localizedGraphGamma_kernel_pivot
#print axioms actualGraphOverlap_is_switchedChart

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
