import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedEscapingPhase31
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Actual tangent read on the original graph-independent all-aerial
two-ground S₂ collar. The direction stays in the zero normal face;
the same old exterior arc has constant phase along this whole line.
The absence of Clean here is essential: the departing edge is real. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5OriginalUnqualifiedEscapingFDeriv_zero31
    (hTwo : m-F.grounds.card+1 = 2) (e : ↥G.arcs)
    (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (x v : CF31A5InnerAmbient31 F) :
    fderiv ℝ (cf31A5OriginalUnqualifiedEscapingPhase31 F ha hAll e)
      (x,(0:ℝ)) (v,(0:ℝ)) = (0 : ℝ × ℝ) := by
  let O := cf31A5OriginalUnqualifiedPairOpen31 F ha hAll e
  let Θ := cf31A5OriginalUnqualifiedEscapingPhase31 F ha hAll e
  let z : CF31A5PositiveAmbient31 F := (x,0)
  let w : CF31A5PositiveAmbient31 F := (v,0)
  let L (t : ℝ) := z+t • w
  have hz : z ∈ O := (cf31A5OriginalUnqualifiedEscapingPhase_zero31 F ha hAll hTwo e j he x).1
  have hn : O ∈ 𝓝 z := (cf31A5OriginalUnqualifiedPairOpen_isOpen31 F ha hAll e).mem_nhds hz
  have hΘ : DifferentiableAt ℝ Θ z :=
    ((cf31A5OriginalUnqualifiedEscapingPhase_contDiffOn31 (k:=1) F ha hAll e).contDiffAt
      hn).differentiableAt le_rfl
  have hL : HasDerivAt L w 0 := by
    apply (hasDerivAt_const_add_iff z).mpr
    simpa only [one_smul] using HasDerivAt.smul_const (hasDerivAt_id' (0:ℝ)) w
  have hL0 : z = L 0 := by
    change z = z+(0:ℝ) • w
    rw [zero_smul,add_zero]
  have hchain : HasDerivAt (fun t => Θ (L t)) ((fderiv ℝ Θ z) w) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hΘ.hasFDerivAt hL hL0
  have eΘ : (fun t => Θ (L t)) =ᶠ[𝓝 (0:ℝ)] (fun _ : ℝ => ((1,0) : ℝ × ℝ)) := by
    apply Filter.Eventually.of_forall
    intro t
    have hLr : L t = (x+t • v,(0:ℝ)) := by
      apply Prod.ext
      · rfl
      · change (0:ℝ)+t*0 = 0
        rw [mul_zero,add_zero]
    change Θ (L t) = ((1,0) : ℝ × ℝ)
    rw [hLr]
    exact (cf31A5OriginalUnqualifiedEscapingPhase_zero31 F ha hAll hTwo e j he (x+t • v)).2
  have hconst : HasDerivAt (fun _ : ℝ => ((1,0) : ℝ × ℝ)) 0 (0:ℝ) :=
    hasDerivAt_const (0:ℝ) ((1,0) : ℝ × ℝ)
  exact hchain.unique (hconst.congr_of_eventuallyEq eΘ)

theorem cf31A5OriginalUnqualifiedEscapingCircle_zero31
    (hTwo : m-F.grounds.card+1 = 2) (e : ↥G.arcs)
    (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (x v : CF31A5InnerAmbient31 F) :
    cf31CircleForm (cf31A5OriginalUnqualifiedEscapingPhase31 F ha hAll e (x,(0:ℝ)))
      (fderiv ℝ (cf31A5OriginalUnqualifiedEscapingPhase31 F ha hAll e) (x,(0:ℝ)) (v,(0:ℝ))) /
      (2 * Real.pi) = 0 := by
  rw [cf31A5OriginalUnqualifiedEscapingFDeriv_zero31 F ha hAll hTwo e j he x v]
  change (_*(0:ℝ) - _*0)/(2*Real.pi) = 0
  rw [mul_zero,mul_zero,sub_self,zero_div]

#print axioms cf31A5OriginalUnqualifiedEscapingFDeriv_zero31
#print axioms cf31A5OriginalUnqualifiedEscapingCircle_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
