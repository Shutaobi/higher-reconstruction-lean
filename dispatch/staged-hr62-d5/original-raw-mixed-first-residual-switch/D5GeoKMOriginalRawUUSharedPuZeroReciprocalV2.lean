import D5GeoKMUniversalOriginalRawUUPairSharedCover

/-! The complementary closed condition Pu=0 in the existing actual
raw UU pair forces V to be a unit, on arbitrary test rings. The
unique factorization is through the already existing original
cross-first graph cut; we do not replace the whole UU cut by V-open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch HROriginalKMRawGraphPrincipalOpens
universe u v
variable (K : Type u) [Field K] [CharZero K]

local instance rawUUPuZeroAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawUUPuZeroSharedRing (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K false f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K false f J))

variable (f g : Fin 4 → Bool) (J : Finset (Fin 4)) (h : originalVFrameDiff f g ⊆ J)
variable {T : Type v} [CommRing T]

theorem originalRawUUShared_V_is_actual_firstMark :
    rawSameSideFstRing K false f J (originalWholeRawU_V K f) = rawMixedFirstRatioDen K false f J :=
  rawSameSideFstRing_mk K false f J (originalRawWholeFirstRatio K)

theorem originalRawUUShared_PuZero_V_unit (φ : WholeRawSameSideCut K false f J →+* T)
    (hPu : φ (originalRawUUPairRightRead K f g J h (originalWholeRawU_Pu K g)) = 0) :
    IsUnit (φ (rawMixedFirstRatioDen K false f J)) := by
  let F := rawSameSideFstRing K false f J
  let a := φ (F (originalWholeRawU_V K f))
  let b := φ (F (originalWholeRawU_Pu K f))
  have h0 : b = 0 :=
    (congrArg φ (originalRawUUPair_reads_same_Pu K f g J h)).symm.trans hPu
  have hc : IsCoprime a b := by
    apply (Ideal.sup_eq_top_iff_isCoprime a b).mp
    rw [← Ideal.span_insert]
    exact originalWholeRawU_V_Pu_unitIdeal K f (φ.comp F)
  obtain ⟨x, y, hb⟩ := hc
  rw [h0, mul_zero, add_zero] at hb
  rw [← originalRawUUShared_V_is_actual_firstMark K f J]
  exact isUnit_of_mul_eq_one _ x ((mul_comm _ _).trans hb)

private def rawUUSharedPuZeroLocLift (φ : WholeRawSameSideCut K false f J →+* T)
    (hPu : φ (originalRawUUPairRightRead K f g J h (originalWholeRawU_Pu K g)) = 0) :
    Localization.Away (rawMixedFirstRatioDen K false f J) →+* T :=
  IsLocalization.Away.lift (S := Localization.Away (rawMixedFirstRatioDen K false f J))
    (g := φ) (rawMixedFirstRatioDen K false f J) (originalRawUUShared_PuZero_V_unit K f g J h φ hPu)

theorem originalRawUUShared_PuZero_reciprocal_unique (φ : WholeRawSameSideCut K false f J →+* T)
    (hPu : φ (originalRawUUPairRightRead K f g J h (originalWholeRawU_Pu K g)) = 0) :
    ∃! ψ : ActualRawProjectiveFrameCut K ⟨false, f⟩ J →+* T,
      ψ.comp (wholeRawSameSideCutFirstRatioRestriction K false f J) = φ := by
  let e : Localization.Away (rawMixedFirstRatioDen K false f J) ≃+*
      ActualRawProjectiveFrameCut K ⟨false, f⟩ J :=
    wholeRawSameSideCutFirstRatioEquiv K false f J
  let lift := rawUUSharedPuZeroLocLift K f g J h φ hPu
  let a := algebraMap (WholeRawSameSideCut K false f J) (Localization.Away (rawMixedFirstRatioDen K false f J))
  have hread (x : WholeRawSameSideCut K false f J) : lift (a x) = φ x :=
    IsLocalization.Away.lift_eq _ _ _
  refine ⟨lift.comp e.symm.toRingHom, ?_, ?_⟩
  · apply RingHom.ext
    intro x
    change lift (e.symm (e (a x))) = φ x
    rw [RingEquiv.symm_apply_apply, hread]
  · intro ψ hψ
    have he : ψ.comp e.toRingHom = lift := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (rawMixedFirstRatioDen K false f J))
      apply RingHom.ext
      intro x
      change ψ (wholeRawSameSideCutFirstRatioRestriction K false f J x) = lift (a x)
      exact (DFunLike.congr_fun hψ x).trans (hread x).symm
    apply RingHom.ext
    intro x
    obtain ⟨z, rfl⟩ := e.surjective x
    change ψ (e z) = lift (e.symm (e z))
    rw [RingEquiv.symm_apply_apply]
    exact DFunLike.congr_fun he z

#print axioms originalRawUUShared_V_is_actual_firstMark
#print axioms originalRawUUShared_PuZero_V_unit
#print axioms originalRawUUShared_PuZero_reciprocal_unique

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
