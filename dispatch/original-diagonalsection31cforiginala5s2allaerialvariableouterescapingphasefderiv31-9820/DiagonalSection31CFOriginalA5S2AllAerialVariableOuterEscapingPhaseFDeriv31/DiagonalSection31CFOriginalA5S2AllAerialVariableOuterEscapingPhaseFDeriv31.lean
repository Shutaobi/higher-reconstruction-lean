import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterEscapingDArg31
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Batteries.Tactic.OpenPrivate

/-! On the genuine positive-gap neighborhood of radius zero, the actual
signed escaping phase is the same rational pair. Its second coordinate
is the original radius times a smooth quotient. This reads the
ambient Fréchet derivative, not just the constant face restriction;
the circle form has the original direct-minus-reflected sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Filter Topology

open private cf31A5OriginalVariableOuterSignedGap_contDiff31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterEscapingGapSmooth31
open private cf31A5OriginalVariableOuter_mulRadius_fderiv_zero31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterEscapingGapFDeriv31
open private cf31A5OriginalUnqualifiedAerial_contDiff31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedRawSmooth31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5OriginalVariableOuterEscapingPhase_sndFDeriv_zero31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (y : CF31A5VariableOuterSites31 F) (hy : StrictMono y)
    (x : CF31A5InnerAmbient31 F) (v : CF31A5VariableOuterAmbient31 F) :
    let Θ := fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterEscapingPhase31 F ha hAll q.1 e q.2
    let z : CF31A5VariableOuterAmbient31 F := (y,(x,0))
    let a := aerial x (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll e.val.1)
    let Δ := y (cfRealExactGroundMark31 F) - y (cfRealExactGroundOutside31 F j)
    DifferentiableAt ℝ Θ z ∧ (fderiv ℝ Θ z v).2 = 2*(v.2.2*a.2/Δ) := by
  intro Θ z a₀ Δ
  let W := CF31A5VariableOuterAmbient31 F
  let D₀ := CF31A5PositiveAmbient31 F
  let X := CF31A5InnerAmbient31 F
  let g : W → ℝ × ℝ := cf31A5OriginalVariableOuterSignedGap31 F ha hAll false e.val.1 j
  let a (q : W) := aerial q.2.1 (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll e.val.1)
  let S (q : W) := radius (g q)
  let O : Set W := {q | 0 < S q}
  let R (q : W) :=
    (((g q).1*(g q).1-(g q).2*(g q).2)/S q,(2*(g q).1*(g q).2)/S q)
  let f (q : W) := (2*(g q).1*(a q).2)/S q
  let K (q : W) := q.2.2 * f q
  have hg : ContDiff ℝ 1 g :=
    cf31A5OriginalVariableOuterSignedGap_contDiff31 F ha hAll false e.val.1 j
  have hS : ContDiff ℝ 1 S := (hg.fst.mul hg.fst).add (hg.snd.mul hg.snd)
  have hzO : z ∈ O := by
    change 0 < radius (cf31A5OriginalVariableOuterSignedGap31 F ha hAll false e.val.1 j z)
    rw [← cf31A5OriginalVariableOuterDirectGap_read31 F ha hAll e j he z]
    exact (cf31A5OriginalVariableOuterEscapingPhase_zero31 F ha hAll y hy e j he x).1.1
  have hO : IsOpen O := isOpen_Ioi.preimage hS.continuous
  have hN : O ∈ 𝓝 z := hO.mem_nhds hzO
  have hne (q : W) (hq : q ∈ O) : S q ≠ 0 :=
    ne_of_gt (show 0 < S q from hq)
  have htwo : ContDiff ℝ 1 (fun _ : W => (2 : ℝ)) := contDiff_const
  have hleft : ContDiff ℝ 1 (fun q : W => (g q).1*(g q).1-(g q).2*(g q).2) :=
    (hg.fst.mul hg.fst).sub (hg.snd.mul hg.snd)
  have hright : ContDiff ℝ 1 (fun q : W => 2*(g q).1*(g q).2) :=
    (htwo.mul hg.fst).mul hg.snd
  have hR : ContDiffOn ℝ 1 R O :=
    (hleft.contDiffOn.fun_div hS.contDiffOn hne).prodMk
      (hright.contDiffOn.fun_div hS.contDiffOn hne)
  have hread (q : W) (hq : q ∈ O) : Θ q = R q :=
    cf31A5OriginalVariableOuterEscapingPhase_rationalRead31 F ha hAll e j he q
      (show 0 < radius (g q) from hq)
  have heR : Θ =ᶠ[𝓝 z] R := Filter.Eventually.mono hN hread
  have hRAt : DifferentiableAt ℝ R z := (hR.contDiffAt hN).differentiableAt le_rfl
  have hΘ : HasFDerivAt Θ (fderiv ℝ R z) z :=
    hRAt.hasFDerivAt.congr_of_eventuallyEq heR
  refine ⟨hΘ.differentiableAt, ?_⟩
  have hx : ContDiff ℝ 1 (fun q : W => q.2.1) :=
    (contDiff_fst : ContDiff ℝ 1 (Prod.fst : D₀ → X)).comp contDiff_snd
  have ha' : ContDiff ℝ 1 a :=
    (cf31A5OriginalUnqualifiedAerial_contDiff31 F
      (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll e.val.1)).comp hx
  have hf : ContDiffOn ℝ 1 f O :=
    ((htwo.mul hg.fst).mul ha'.snd).contDiffOn.fun_div hS.contDiffOn hne
  have hrad : ContDiff ℝ 1 (fun q : W => q.2.2) :=
    (contDiff_snd : ContDiff ℝ 1 (Prod.snd : D₀ → ℝ)).comp contDiff_snd
  have hK : DifferentiableAt ℝ K z :=
    ((hrad.contDiffOn.mul hf).contDiffAt hN).differentiableAt le_rfl
  have heK : (fun q : W => (Θ q).2) =ᶠ[𝓝 z] K := by
    refine Filter.Eventually.mono hN fun q hq => ?_
    have eq := congrArg (fun p : ℝ × ℝ => p.2) (hread q hq)
    change (Θ q).2 = (2*(g q).1*(g q).2)/S q at eq
    change (Θ q).2 = q.2.2*(2*(g q).1*(a q).2/S q)
    refine eq.trans ?_
    change (2*(g q).1*(q.2.2*(a q).2))/S q =
      q.2.2*(2*(g q).1*(a q).2/S q)
    simp only [div_eq_mul_inv]
    ring
  let P : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hΘ₂ : HasFDerivAt (fun q : W => (Θ q).2) (P.comp (fderiv ℝ R z)) z :=
    P.hasFDerivAt.comp z hΘ
  have hL : P.comp (fderiv ℝ R z) = fderiv ℝ K z :=
    hΘ₂.unique (hK.hasFDerivAt.congr_of_eventuallyEq heK)
  have h₂ : (fderiv ℝ Θ z v).2 = fderiv ℝ K z v := by
    rw [hΘ.fderiv]
    exact congrArg (fun L : W →L[ℝ] ℝ => L v) hL
  have hK₀ : fderiv ℝ K z v = v.2.2 * f z :=
    cf31A5OriginalVariableOuter_mulRadius_fderiv_zero31 F f z v rfl
      ((hf.contDiffAt hN).differentiableAt le_rfl)
  have hg₀ : g z = (Δ,0) := by
    change (Δ+(0:ℝ)*a₀.1,(0:ℝ)*a₀.2) = (Δ,0)
    simp only [zero_mul,add_zero]
  have hS₀ : S z = Δ*Δ := by
    change (g z).1*(g z).1 + (g z).2*(g z).2 = _
    rw [hg₀]
    simp only [zero_mul,add_zero]
  have hΔ : Δ ≠ 0 := by
    intro h
    have hpos : 0 < S z := hzO
    rw [hS₀,h,zero_mul] at hpos
    exact (lt_irrefl 0) hpos
  have hf₀ : f z = 2*a₀.2/Δ := by
    change (2*(g z).1*(a z).2)/S z = 2*(a z).2/Δ
    rw [hS₀,hg₀]
    change (2*Δ*(a z).2)/(Δ*Δ) = 2*(a z).2/Δ
    refine (div_eq_iff (mul_ne_zero hΔ hΔ)).2 ?_
    calc
      2*Δ*(a z).2 = (2*(a z).2)*Δ := by ring
      _ = (2*(a z).2/Δ)*(Δ*Δ) := by rw [← mul_assoc, div_mul_cancel₀ _ hΔ]
  rw [h₂,hK₀,hf₀]
  simp only [div_eq_mul_inv]
  ring

theorem cf31A5OriginalVariableOuterEscapingPhase_fderivCircle_zero31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (y : CF31A5VariableOuterSites31 F) (hy : StrictMono y)
    (x : CF31A5InnerAmbient31 F) (v : CF31A5VariableOuterAmbient31 F) :
    let z : CF31A5VariableOuterAmbient31 F := (y,(x,0))
    let Θ := fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterEscapingPhase31 F ha hAll q.1 e q.2
    let g := fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll q.1 (cf31A5CodimDirectPair31 e) q.2
    let h := fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll q.1 (cf31A5CodimReflectedPair31 e) q.2
    cf31CircleForm (Θ z) (fderiv ℝ Θ z v) / (2*Real.pi) =
      (dArg (g z) (fderiv ℝ g z v) - dArg (h z) (fderiv ℝ h z v)) / (2*Real.pi) := by
  intro z Θ g h
  have h₀ : Θ z = (1,0) :=
    (cf31A5OriginalVariableOuterEscapingPhase_zero31 F ha hAll y hy e j he x).2
  have h₂ := (cf31A5OriginalVariableOuterEscapingPhase_sndFDeriv_zero31 F ha hAll e j he y hy x v).2
  have hR := cf31A5OriginalVariableOuterEscapingDArg_zero31 F ha hAll e j he y hy x v
  rw [h₀]
  change (1*(fderiv ℝ Θ z v).2 - 0*(fderiv ℝ Θ z v).1) / (2*Real.pi) = _
  simp only [one_mul,zero_mul,sub_zero]
  change (fderiv ℝ Θ z v).2 = _ at h₂
  exact (congrArg (fun t : ℝ => t/(2*Real.pi)) h₂).trans hR.symm

#print axioms cf31A5OriginalVariableOuterEscapingPhase_sndFDeriv_zero31
#print axioms cf31A5OriginalVariableOuterEscapingPhase_fderivCircle_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
