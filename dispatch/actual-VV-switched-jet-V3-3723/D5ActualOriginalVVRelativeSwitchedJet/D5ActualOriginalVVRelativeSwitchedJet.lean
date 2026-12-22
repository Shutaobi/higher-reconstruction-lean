import D5ActualSqZeroScalarMap
import D5ActualOriginalResidualRelativeJet
import D5GeoKMOriginalResidualAmbientPivotLocalization

/-! Lift the actual residual pivot jet through the actual original
switch localization. The residue projection is the identity before
localization and exactly the open map afterwards, which is what
makes the true switched denominator invertible in this jet. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal UniversalResidual HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K]
variable (r : Fin 5)

local instance originalResidualOverlapJetPivotRing : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)

theorem originalVVRelativePivotJet_fst (dp dq a : EAt K r) :
    (residualPivotRelativeJet K r dp dq a).fst = a := by
  let f : EAt K r →+* EAt K r :=
    (TrivSqZeroExt.fstHom (EAt K r) (EAt K r) (EAt K r)).toRingHom.comp
      (residualPivotRelativeJet K r dp dq)
  have h : f = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a₀
      change (residualPivotRelativeJet K r dp dq (eAtCoeff K r a₀)).fst = eAtCoeff K r a₀
      rw [residualPivotRelativeJet_C]
      exact actualMvJet_fst _ _ _
    · intro k
      cases k
      · change (residualPivotRelativeJet K r dp dq (pAt K r)).fst = pAt K r
        rw [residualPivotRelativeJet_P, TrivSqZeroExt.fst_mk]
      · change (residualPivotRelativeJet K r dp dq (qAt K r)).fst = qAt K r
        rw [residualPivotRelativeJet_Q, TrivSqZeroExt.fst_mk]
  exact RingHom.congr_fun h a

variable [CharZero K] (J : Finset (Fin 4))

def originalVVRelativePivotOpenJet (dp dq : EAt K r) :
    EAt K r →+* TrivSqZeroExt (SwitchedPivot K r J) (SwitchedPivot K r J) :=
  (actualSqZeroScalarMap (openSwitchedPivot K r J)).comp (residualPivotRelativeJet K r dp dq)

omit [CharZero K] in
private theorem originalVVRelativePivotOpenJet_unit (dp dq : EAt K r) :
    IsUnit (originalVVRelativePivotOpenJet K r J dp dq (pivotSwitchDenominator K r J)) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  change IsUnit ((actualSqZeroScalarMap (openSwitchedPivot K r J)
    (residualPivotRelativeJet K r dp dq (pivotSwitchDenominator K r J))).fst)
  rw [actualSqZeroScalarMap_fst, originalVVRelativePivotJet_fst]
  exact IsLocalization.Away.algebraMap_isUnit (S := SwitchedPivot K r J) (pivotSwitchDenominator K r J)

def originalVVRelativeSwitchedJet (dp dq : EAt K r) :
    SwitchedPivot K r J →+* TrivSqZeroExt (SwitchedPivot K r J) (SwitchedPivot K r J) :=
  IsLocalization.Away.lift (S := SwitchedPivot K r J) (g := originalVVRelativePivotOpenJet K r J dp dq)
    (pivotSwitchDenominator K r J) (originalVVRelativePivotOpenJet_unit K r J dp dq)

omit [CharZero K] in
theorem originalVVRelativeSwitchedJet_read (dp dq a : EAt K r) :
    originalVVRelativeSwitchedJet K r J dp dq (openSwitchedPivot K r J a) =
      actualSqZeroScalarMap (openSwitchedPivot K r J) (residualPivotRelativeJet K r dp dq a) :=
  IsLocalization.Away.lift_eq (S := SwitchedPivot K r J) (g := originalVVRelativePivotOpenJet K r J dp dq)
    (pivotSwitchDenominator K r J) (originalVVRelativePivotOpenJet_unit K r J dp dq) a

#print axioms originalVVRelativePivotJet_fst
#print axioms originalVVRelativeSwitchedJet_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
