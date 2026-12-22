import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialCleanCodimInnerPhase31
import HigherReconstruction.DiagonalSection31CFOriginalA5OrderedPairCircle31
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! On the native clean all-aerial S₂ face, the exact ambient edge
angle pulled back along (v,0) is the frozen printed angle row of
the actual decoded inner arc. The proof compares genuine tangent
germs and derivatives on the same half-plane chart. No chosen
phase or boundary pullback equality is an input. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Topology

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (ha : 0 < F.aerials.card)
variable (y : (cfRealNearOuter31 F h).X (K:=ℝ))
variable (hAll : F.aerials = Finset.univ)

theorem cf31A5AllAerialCleanCodimTangent_innerRow31
    (e : ↥G.arcs)
    (x : OpenChart ℝ (F.aerials.card-1) F.grounds.card) (v : CF31A5InnerAmbient31 F) :
    let a := cf31A5AllAerialOriginalInnerArcDecoded31 F h ha hAll e
    let Θ := cf31A5AllAerialAmbientCodimPhase31 F h ha y hAll e
    cf31CircleForm (Θ (x.val,(0:ℝ))) (fderiv ℝ Θ (x.val,(0:ℝ)) (v,(0:ℝ))) /
      (2 * Real.pi) = printedCFAngleForm31 x.val v a.1 a.2 / (2 * Real.pi) := by
  intro a Θ
  let O := cf31A5AllAerialMixedCommonOpen31 F h ha y hAll
  let z : CF31A5PositiveAmbient31 F := (x.val,0)
  let w : CF31A5PositiveAmbient31 F := (v,0)
  let L (t : ℝ) := z+t • w
  let f (t : ℝ) := cf31PrintedOrderedPairPhase31 (x.val+t • v) a.1 a.2
  have hz : z ∈ O := cf31A5AllAerialMixedCommonOpen_zero31 F h ha y hAll x
  have hn : O ∈ 𝓝 z := (cf31A5AllAerialMixedCommonOpen_isOpen31 F h ha y hAll).mem_nhds hz
  have hΘ : DifferentiableAt ℝ Θ z :=
    ((cf31A5AllAerialAmbientCodimPhase_contDiffOn31 (k:=1) F h ha y hAll e).contDiffAt
      hn).differentiableAt le_rfl
  have hL : HasDerivAt L w 0 := by
    apply (hasDerivAt_const_add_iff z).mpr
    simpa only [one_smul] using HasDerivAt.smul_const (hasDerivAt_id' (0:ℝ)) w
  have hL0 : z = L 0 := by
    change z = z+(0:ℝ) • w
    rw [zero_smul,add_zero]
  have hchain : HasDerivAt (fun t => Θ (L t)) ((fderiv ℝ Θ z) w) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hΘ.hasFDerivAt hL hL0
  have hnL : O ∈ 𝓝 (L (0:ℝ)) := by
    rw [← hL0]
    exact hn
  have hNO : {t : ℝ | L t ∈ O} ∈ 𝓝 (0:ℝ) := hL.continuousAt hnL
  have eΘ : f =ᶠ[𝓝 (0:ℝ)] (fun t => Θ (L t)) := by
    filter_upwards [hNO] with t ht
    exact (cf31A5AllAerialCleanCodimPhase_innerRead31 F h ha y hAll e ⟨L t,ht⟩).symm
  have hf := hchain.congr_of_eventuallyEq eΘ
  have e₁ : deriv (fun t => (f t).1) 0 = ((fderiv ℝ Θ z) w).1 :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt (0:ℝ) hf).deriv
  have e₂ : deriv (fun t => (f t).2) 0 = ((fderiv ℝ Θ z) w).2 :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt (0:ℝ) hf).deriv
  have hval : Θ z = cf31PrintedOrderedPairPhase31 x.val a.1 a.2 :=
    cf31A5AllAerialCleanCodimPhase_innerRead31 F h ha y hAll e ⟨z,hz⟩
  have eAngle : cf31CircleForm (cf31PrintedOrderedPairPhase31 x.val a.1 a.2)
      (deriv (fun t => (f t).1) 0,deriv (fun t => (f t).2) 0) =
        printedCFAngleForm31 x.val v a.1 a.2 :=
    cf31PrintedOrderedPairPhase_circlePullback31 x v a.1 a.2
      (cf31A5AllAerialOriginalInnerArcDecoded_proper31 F h ha hAll e)
  rw [e₁,e₂] at eAngle
  change cf31CircleForm (Θ z) ((fderiv ℝ Θ z) w) / (2 * Real.pi) = _
  rw [hval]
  exact congrArg (fun q : ℝ => q / (2*Real.pi)) eAngle

#print axioms cf31A5AllAerialCleanCodimTangent_innerRow31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
