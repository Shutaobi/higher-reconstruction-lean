import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialAmbientCodimPhase31
import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialEscapingCodimPhase31
import HigherReconstruction.DiagonalSection31CFOriginalA5OrderedArcFDeriv31

/-! The actual escaping edge's row in the original A.5 boundary
pullback is zero. The ambient phase is the literal native formula,
so the proof only uses constancy on the tangent line inside the
zero-normal face, never constancy in its outward direction. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialEscapingCodimFDeriv_zero31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (v : CF31A5InnerAmbient31 F) :
    fderiv ℝ (cf31A5AllAerialAmbientCodimPhase31 F h ha y hAll e)
      (x.val,(0:ℝ)) (v,(0:ℝ)) = (0 : ℝ × ℝ) := by
  let O := cf31A5AllAerialMixedCommonOpen31 F h ha y hAll
  let Θ := cf31A5AllAerialAmbientCodimPhase31 F h ha y hAll e
  let z : CF31A5PositiveAmbient31 F := (x.val,0)
  let w : CF31A5PositiveAmbient31 F := (v,0)
  let L (t : ℝ) := z+t • w
  have hz : z ∈ O := cf31A5AllAerialMixedCommonOpen_zero31 F h ha y hAll x
  have hn : O ∈ 𝓝 z := (cf31A5AllAerialMixedCommonOpen_isOpen31 F h ha y hAll).mem_nhds hz
  have hΘ : DifferentiableAt ℝ Θ z :=
    (((cf31A5AllAerialAmbientCodimPhase_contDiffOn31 (k:=1) F h ha y hAll e).contDiffAt
      hn).differentiableAt le_rfl)
  have hL : HasDerivAt L w 0 := by
    apply (hasDerivAt_const_add_iff z).mpr
    simpa only [one_smul] using HasDerivAt.smul_const (hasDerivAt_id' (0:ℝ)) w
  have hL0 : z = L 0 := by
    change z = z+(0:ℝ) • w
    rw [zero_smul,add_zero]
  have hchain : HasDerivAt (fun t => Θ (L t)) ((fderiv ℝ Θ z) w) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hΘ.hasFDerivAt hL hL0
  have hLcont : ContinuousAt L (0:ℝ) := hL.continuousAt
  have hnL : O ∈ 𝓝 (L (0:ℝ)) := by
    rw [← hL0]
    exact hn
  have hNO : {t : ℝ | L t ∈ O} ∈ 𝓝 (0:ℝ) := hLcont hnL
  have eΘ : (fun t => Θ (L t)) =ᶠ[𝓝 (0:ℝ)] (fun _ : ℝ => ((1,0) : ℝ × ℝ)) := by
    filter_upwards [hNO] with t ht
    have hLr : (L t).2 = 0 := by
      change (0:ℝ)+t*0 = 0
      rw [mul_zero,add_zero]
    exact (cf31A5AllAerialAmbientCodimPhase_read31 F h ha y hAll e ⟨L t,ht⟩).trans
      (cf31A5AllAerialEscapingCodimPhase_zero31 F h ha y hAll e j he ⟨L t,ht⟩ hLr)
  have hconst : HasDerivAt (fun _ : ℝ => ((1,0) : ℝ × ℝ)) 0 (0:ℝ) :=
    hasDerivAt_const (0:ℝ) ((1,0) : ℝ × ℝ)
  exact hchain.unique (hconst.congr_of_eventuallyEq eΘ)

theorem cf31A5AllAerialEscapingCodimCircle_zero31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (v : CF31A5InnerAmbient31 F) :
    cf31CircleForm (cf31A5AllAerialAmbientCodimPhase31 F h ha y hAll e (x.val,(0:ℝ)))
      (fderiv ℝ (cf31A5AllAerialAmbientCodimPhase31 F h ha y hAll e) (x.val,(0:ℝ)) (v,(0:ℝ))) /
      (2 * Real.pi) = 0 := by
  rw [cf31A5AllAerialEscapingCodimFDeriv_zero31 F h ha y hAll e j he x v]
  change (_*(0:ℝ) - _*0)/(2*Real.pi) = 0
  rw [mul_zero,mul_zero,sub_self,zero_div]

#print axioms cf31A5AllAerialEscapingCodimFDeriv_zero31
#print axioms cf31A5AllAerialEscapingCodimCircle_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
