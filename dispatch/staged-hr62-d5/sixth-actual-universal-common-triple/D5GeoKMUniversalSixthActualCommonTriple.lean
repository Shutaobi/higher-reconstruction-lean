import D5GeoKMUniversalSixthActualFivePivotIntersections
import D5GeoKMOriginalResidualCanonicalPivotTransition

/-! Actual sixth–r–s triple compatibility. The triangle uses the
verified original r–s graph transition and the degree-zero reading
to the same sixth V-open. It is not a construction of the global
scheme or an assertion that arbitrary tensor commutes with closure. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual OriginalRatioAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance sixthTriplePivotRing (r : Fin 5) : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)
local instance sixthTriplePivotModule (r : Fin 5) : Module (EAt K r) (EAt K r) :=
  @Semiring.toModule (EAt K r) (Ideal.Quotient.semiring (pivotAtIdeal K r))
local instance sixthTriplePivotAction (r : Fin 5) : DistribMulAction (EAt K r) (EAt K r) :=
  (sixthTriplePivotModule K r).toDistribMulAction
local instance sixthTripleOldRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance sixthTripleOldModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance sixthTripleOldAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (sixthTripleOldModule K).toDistribMulAction

def originalSwitchedPivotToSixth (p : Fin 5) (J : Finset (Fin 4)) :
    SwitchedPivot K p J →+* OldUPrincipalV K :=
  (universalOldVDenseToSixth K).comp (localizedResidualSigma K p J)

theorem sixthPivotToSixthCommonEquiv_all (p : Fin 5) (a : EAt K p) :
    sixthPivotToSixthCommonEquiv K p (sixthPivotDoubleRead K p a) =
      universalOldVDenseToSixth K (residualDenseSigma K p a) := by
  change exactOldVDenseUToSixthV K (sixthPivotToOldCommonEquiv K p
    (sixthPivotFromDenseRead K p (residualOpen K p a))) = _
  rw [sixthPivotToOldCommonEquiv_read, exactOldVDenseUToSixthV_read]
  change universalOldVDenseToSixth K (residualDenseToOld K p (residualOpen K p a)) = _
  rw [residualDenseToOld_read]

theorem originalSwitchedPivotToSixth_chart (p : Fin 5) (J : Finset (Fin 4)) (a : EAt K p) :
    originalSwitchedPivotToSixth K p J (openSwitchedPivot K p J a) =
      sixthPivotToSixthCommonEquiv K p (sixthPivotDoubleRead K p a) := by
  change universalOldVDenseToSixth K (localizedResidualSigma K p J (openSwitchedPivot K p J a)) = _
  rw [localizedResidualSigma_read, sixthPivotToSixthCommonEquiv_all]

private theorem originalSwitchedPivotToSixth_mk (p : Fin 5) (J : Finset (Fin 4))
    (a : AmbientOverlap K J) :
    originalSwitchedPivotToSixth K p J
        (actualOverlapQuotReadEquiv K p J
          (Ideal.Quotient.mk (RingHom.ker (localizedGraphGamma K p J)) a)) =
      universalOldVDenseToSixth K (localizedGraphGamma K p J a) := by
  rw [actualOverlapQuotReadEquiv_mk]
  change universalOldVDenseToSixth K (localizedResidualSigma K p J (localizedAmbientPivotRead K p J a)) =
    universalOldVDenseToSixth K (localizedGraphGamma K p J a)
  exact congrArg (universalOldVDenseToSixth K)
    ((DFunLike.congr_fun (localizedGraphGamma_factor_pivot K p J) a).symm)

theorem originalSixth_common_triple (r s : Fin 5) (hrs : r ≤ s) :
    (originalSwitchedPivotToSixth K s (changingSlots r s)).comp
        (originalSwitchedPivotTransition K r s hrs).toRingHom =
      originalSwitchedPivotToSixth K r (changingSlots r s) := by
  let J := changingSlots r s
  let e := actualOverlapQuotReadEquiv K r J
  apply RingHom.ext
  intro a
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := RingHom.ker (localizedGraphGamma K r J))
    (e.symm a)
  have he : e (Ideal.Quotient.mk (RingHom.ker (localizedGraphGamma K r J)) z) = a :=
    (congrArg e hz).trans (e.apply_symm_apply a)
  rw [← he]
  change originalSwitchedPivotToSixth K s J
    (originalSwitchedPivotTransition K r s hrs
      (actualOverlapQuotReadEquiv K r J (Ideal.Quotient.mk (leftGraphIdeal K r s) z))) =
    originalSwitchedPivotToSixth K r J
      (actualOverlapQuotReadEquiv K r J (Ideal.Quotient.mk (leftGraphIdeal K r s) z))
  simp only [originalSwitchedPivotTransition, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    originalGraphOverlapTransition, RingEquiv.ofRingHom_apply, graphOverlapForward_mk]
  rw [originalSwitchedPivotToSixth_mk, originalSwitchedPivotToSixth_mk]
  exact congrArg (universalOldVDenseToSixth K)
    (DFunLike.congr_fun (original_graph_ambient_transition K r s hrs) z)

#print axioms sixthPivotToSixthCommonEquiv_all
#print axioms originalSwitchedPivotToSixth_chart
#print axioms originalSixth_common_triple

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
