import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoNativeOpenFacetChi31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoFactorChiRow31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoFactorCoordinateMeasure31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoChiGauge31

/-! Pullback of the same original edge along the two actual open-face
embeddings. The equality of phase maps holds for all real χ before
taking the derivative. The signs here are the outward-first signs
of the exact two ordered χ gauges. This compares these two native
chart integrals, not an arbitrary compact-face integration field. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open MeasureTheory
attribute [local instance] cf31OriginalFactorMeasurableSpace31

/-- Frame ratios after placing the outward normal first. In the
triple chart multiply by the positive b² to isolate the sign; do not
re-use that positive Jacobian as a boundary density multiplier. -/
theorem cf31COneTwoOpenFacetOutwardSign31 (j : Fin 2) (χ b : ℝ) (hb : 0 < b) :
    -(cf31COneTwoFrameDet31 (fderiv ℝ cf31COneTwoGroundPairChiToPrinted31 ((0:ℝ),χ)))=1 ∧
    -(b^2)*cf31COneTwoFrameDet31 (fderiv ℝ (cf31COneTwoAerialGroundChiToPrinted31 j) (b,χ))=-1 := by
  constructor
  · rw [cf31COneTwoGroundPairChi_det31, neg_neg]
  · rw [cf31COneTwoAerialGroundChi_det31 j (b,χ) hb.ne']
    change -(b^2)*(1/b^2)=-1
    rw [mul_one_div,neg_div,div_self (pow_ne_zero 2 hb.ne')]

def cf31COneTwoGroundOpenFacetPhase31 (G : Graph 0 2) (e : Slot 0 2) (χ : ℝ) : ℝ × ℝ :=
  cf31ARRTWEdgePhase31 G e (cf31COneTwoGroundOpenFacetChiMap31 χ).val

def cf31COneTwoTripleOpenFacetPhase31 (G : Graph 0 2) (e : Slot 0 2) (j : Fin 2) (χ : ℝ) :
    ℝ × ℝ :=
  cf31ARRTWEdgePhase31 G e (cf31COneTwoTripleOpenFacetChiMap31 j χ).val

private theorem cf31COneTwoGroundOpenFacetPhase_fun31 (G : Graph 0 2) (e : Slot 0 2) (j : Fin 2)
    (hj : G.dst e = .inr j) :
    cf31COneTwoGroundOpenFacetPhase31 G e = cf31COneTwoFactorPhaseOnChi31 := by
  funext χ
  let w := cf31COneTwoGroundOpenFacetChiMap31 χ
  obtain ⟨hd,hv,hχ⟩ := cf31COneTwoGroundOpenFacetChiMap_reads31 χ
  have h := cf31COneTwoGroundPair_sameFactorPhase31 G e j hj w hd hv
  change cf31ARRTWEdgePhase31 G e w.val =
    cf31COneTwoFactorPhaseOnChi31 (-cf31COneTwoParentX31 w.val/cf31COneTwoParentH31 w.val) at h
  rw [hχ] at h
  exact h

private theorem cf31COneTwoTripleOpenFacetPhase_fun31 (G : Graph 0 2) (e : Slot 0 2) (j : Fin 2)
    (hj : G.dst e = .inr j) :
    cf31COneTwoTripleOpenFacetPhase31 G e j = cf31COneTwoFactorPhaseOnChi31 := by
  funext χ
  let w := cf31COneTwoTripleOpenFacetChiMap31 j χ
  let u := cf31COneTwoTripleDirection31 j w.val
  obtain ⟨_,hv,hχ⟩ := cf31COneTwoTripleOpenFacetChiMap_reads31 j χ
  have h := cf31COneTwoAerialGround_sameFactorPhase31 G e j hj w hv
  change cf31ARRTWEdgePhase31 G e w.val = cf31COneTwoFactorPhaseOnChi31 (-u.1/u.2) at h
  change -u.1/u.2=χ at hχ
  rw [hχ] at h
  exact h

/-- The C⁺₀,₂ × C⁺₁,₁ and C⁺₁,₁ × C⁺₀,₂ chart integrals
    are the same native density with opposite outward signs. -/
theorem cf31COneTwoOpenFacetSignedChiIntegrals31 (G : Graph 0 2) (e : Slot 0 2) (j : Fin 2)
    (hj : G.dst e = .inr j) :
    let μ := cf31OriginalFactorVolume31 cf31COneTwoOneEdgeFactor31
    let I := ∫ x, cf31COneTwoOneEdgeNormalized31 x ∂μ
    ((∫ χ : ℝ, cf31COneTwoChiRow31 (cf31COneTwoGroundOpenFacetPhase31 G e) χ) = I) ∧
    ((∫ χ : ℝ, -cf31COneTwoChiRow31 (cf31COneTwoTripleOpenFacetPhase31 G e j) χ) = -I) := by
  intro μ I
  rw [cf31COneTwoGroundOpenFacetPhase_fun31 G e j hj,cf31COneTwoTripleOpenFacetPhase_fun31 G e j hj]
  have hRow (χ : ℝ) : cf31COneTwoChiRow31 cf31COneTwoFactorPhaseOnChi31 χ =
      (2/(1+χ^2))/(2*Real.pi) := by
    rw [cf31COneTwoFactorPhaseOnChi_row31]
    change cf31COneTwoOneEdgeFactor31.density (cf31COneTwoFactorChart31 χ)/(2*Real.pi) = _
    exact congrArg (fun a : ℝ => a/(2*Real.pi))
      (cf31COneTwoOneEdgeFactor_density31 (cf31COneTwoFactorChart31 χ))
  have hPos : (∫ χ : ℝ, cf31COneTwoChiRow31 cf31COneTwoFactorPhaseOnChi31 χ) = I :=
    (integral_congr_ae (Filter.Eventually.of_forall hRow)).trans cf31COneTwoFactorCoordinate_integral31.symm
  refine ⟨hPos,?_⟩
  rw [integral_neg, hPos]

#print axioms cf31COneTwoOpenFacetOutwardSign31
#print axioms cf31COneTwoGroundOpenFacetPhase_fun31
#print axioms cf31COneTwoTripleOpenFacetPhase_fun31
#print axioms cf31COneTwoOpenFacetSignedChiIntegrals31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
