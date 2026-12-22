import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleCompactFacet31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoSameFactorPhase31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoWholeGroundPhase31
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both target reads of the actual Codim arc on the entire compact
aerial--ground facet of the same ordered C⁺₁,₂. The matching target
uses the old retained triple until and including its endpoints; the
other target remains a nonzero horizontal gap in the original whole
factor. No change of normalization, extra geometric input, or
endpoint value imposed by fiat. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace

open FaceCensus

open private cf31COneTwoGroundCodimPhaseHelper31 cf31COneTwoGroundCodim_asExistingPhase31
  from HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairLabelledOutwardRow31

theorem cf31COneTwoTripleCompactAngle_outsideGap31 (k j : Fin 2) (hkj : k≠j)
    (θ : cf31COneTwoAngleInterval31) :
    let w := cf31COneTwoTripleCompactAnglePoint31 k θ
    cf31COneTwoParentH31 w.val=0 ∧
      cf31COneTwoParentDelta31 j (cf31COneTwoParentX31 w.val) (cf31COneTwoParentD31 w.val) ≠ 0 := by
  intro w
  let d := cf31COneTwoTripleFaceGroundGap31
  let u := cf31COneTwoCollarEllipseU31 θ.val
  let v := cf31COneTwoCollarEllipseV31 θ.val
  have hg : cf31COneTwoCollarD31 k 0 u v = d := by
    calc
      _ = (2/3:ℝ)*Real.sqrt 3 := by
        unfold cf31COneTwoCollarD31 cf31COneTwoRadialRoot31 cf31COneTwoRadialRadicand31
        norm_num
      _ = d := by
        unfold d cf31COneTwoTripleFaceGroundGap31
        ring
  have E := cf31COneTwoOriginalAngleChart_ambientRead31 k
    (cf31COneTwoTripleCompactAngleParameter31 k θ)
  have hH : cf31COneTwoParentH31 w.val = 0*v :=
    congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.1) E
  have hD : cf31COneTwoParentD31 w.val = cf31COneTwoCollarD31 k 0 u v :=
    congrArg (fun q : CF31COneTwoCollarScalar31 => q.2.2.1) E
  have hX : cf31COneTwoParentX31 w.val =
      0*u+cf31COneTwoGroundSide31 k*cf31COneTwoCollarD31 k 0 u v/2 :=
    congrArg (fun q : CF31COneTwoCollarScalar31 => q.1) E
  have hd : 0 < d := cf31COneTwoTripleFaceGroundGap_pos31
  rw [zero_mul] at hH
  rw [hg] at hD
  rw [hg,zero_mul,zero_add] at hX
  refine ⟨hH,?_⟩
  rw [hX,hD]
  unfold cf31COneTwoParentDelta31
  rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
  · have ej : j=1 := by omega
    subst j
    have e₀ : cf31COneTwoGroundSide31 (0:Fin 2) = -1 := by norm_num [cf31COneTwoGroundSide31]
    have e₁ : cf31COneTwoGroundSide31 (1:Fin 2) = 1 := by norm_num [cf31COneTwoGroundSide31]
    rw [e₀,e₁]
    intro h
    linarith only [h,hd]
  · have ej : j=0 := by omega
    subst j
    have e₀ : cf31COneTwoGroundSide31 (0:Fin 2) = -1 := by norm_num [cf31COneTwoGroundSide31]
    have e₁ : cf31COneTwoGroundSide31 (1:Fin 2) = 1 := by norm_num [cf31COneTwoGroundSide31]
    rw [e₀,e₁]
    intro h
    linarith only [h,hd]

theorem cf31COneTwoTripleCompactAngle_matchingPhase31 {G : Codim 0 2} (e : ↥G.arcs)
    (j : Fin 2) (he : e.val.2 = .inr j) (θ : cf31COneTwoAngleInterval31) :
    let w := cf31COneTwoTripleCompactAnglePoint31 j θ
    cf31ARRTWOriginalCodimPhase31 e w.val =
      cf31COneTwoHarmonicGround31 (cf31COneTwoCollarEllipseU31 θ.val)
        (cf31COneTwoCollarEllipseV31 θ.val) := by
  intro w
  let F := cf31COneTwoGroundCodimPhaseHelper31 j
  have eD := (cf31COneTwoTripleCompactAnglePoint_reads31 j θ).2
  have h := cf31COneTwoTripleGroundEdge_read31 F (.inr 0) j rfl w
  change cf31ARRTWEdgePhase31 F (.inr 0) w.val =
    cf31COneTwoHarmonicGround31 (cf31COneTwoTripleDirection31 j w.val).1
      (cf31COneTwoTripleDirection31 j w.val).2 at h
  rw [eD] at h
  exact (cf31COneTwoGroundCodim_asExistingPhase31 e j he w.val).trans h

private theorem cf31COneTwoTripleCompactAngle_horizontalPhase31 (a : ℝ) (ha : a ≠ 0) :
    cf31COneTwoHarmonicGround31 a 0 = (1,0) := by
  have hv : 0 < radius ((a,(0:ℝ)) : ℝ × ℝ) := by
    change 0 < a*a+(0:ℝ)*0
    rw [zero_mul,add_zero]
    exact mul_self_pos.mpr ha
  unfold cf31COneTwoHarmonicGround31
  rw [neg_zero]
  let z := cf31UnitPhase (a,(0:ℝ))
  have hCircle : radius z = 1 := cf31UnitPhase_radius (a,0) hv
  apply Prod.ext
  · change z.1*z.1-z.2*(-z.2)=1
    rw [mul_neg,sub_neg_eq_add]
    exact hCircle
  · change z.2*z.1+z.1*(-z.2)=0
    ring

theorem cf31COneTwoTripleCompactAngle_oppositePhase31 {G : Codim 0 2} (e : ↥G.arcs)
    (k j : Fin 2) (he : e.val.2 = .inr j) (hkj : k≠j) (θ : cf31COneTwoAngleInterval31) :
    cf31ARRTWOriginalCodimPhase31 e (cf31COneTwoTripleCompactAnglePoint31 k θ).val = (1,0) := by
  let w := cf31COneTwoTripleCompactAnglePoint31 k θ
  let F := cf31COneTwoGroundCodimPhaseHelper31 j
  let δ := cf31COneTwoParentDelta31 j (cf31COneTwoParentX31 w.val) (cf31COneTwoParentD31 w.val)
  obtain ⟨hH,h⟩ := cf31COneTwoTripleCompactAngle_outsideGap31 k j hkj θ
  have hd : δ ≠ 0 := h
  have hn : 0 < δ*δ+cf31COneTwoParentH31 w.val*cf31COneTwoParentH31 w.val :=
    add_pos_of_pos_of_nonneg (mul_self_pos.mpr hd) (mul_self_nonneg _)
  have ePhase := cf31COneTwoWholeGroundEdge_read31 F (.inr 0) j rfl w hn
  change cf31ARRTWEdgePhase31 F (.inr 0) w.val =
    cf31COneTwoHarmonicGround31 δ (cf31COneTwoParentH31 w.val) at ePhase
  rw [hH] at ePhase
  exact (cf31COneTwoGroundCodim_asExistingPhase31 e j he w.val).trans
    (ePhase.trans (cf31COneTwoTripleCompactAngle_horizontalPhase31 δ hd))

theorem cf31COneTwoTripleCompactAngle_matchingEndpoint31 {G : Codim 0 2} (e : ↥G.arcs)
    (j : Fin 2) (he : e.val.2 = .inr j) (θ : cf31COneTwoAngleInterval31)
    (hθ : θ.val=0 ∨ θ.val=Real.pi) :
    cf31ARRTWOriginalCodimPhase31 e (cf31COneTwoTripleCompactAnglePoint31 j θ).val = (1,0) := by
  have hv : cf31COneTwoCollarEllipseV31 θ.val = 0 := by
    unfold cf31COneTwoCollarEllipseV31
    rcases hθ with h | h
    · rw [h,Real.sin_zero,mul_zero]
    · rw [h,Real.sin_pi,mul_zero]
  have hu : cf31COneTwoCollarEllipseU31 θ.val ≠ 0 := by
    intro h
    have e := cf31COneTwoCollarEllipseMoment31 θ.val
    rw [h,hv] at e
    norm_num at e
  have h := cf31COneTwoTripleCompactAngle_matchingPhase31 e j he θ
  rw [hv] at h
  exact h.trans (cf31COneTwoTripleCompactAngle_horizontalPhase31 _ hu)

#print axioms cf31COneTwoTripleCompactAngle_outsideGap31
#print axioms cf31COneTwoTripleCompactAngle_matchingPhase31
#print axioms cf31COneTwoTripleCompactAngle_oppositePhase31
#print axioms cf31COneTwoTripleCompactAngle_matchingEndpoint31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
end
