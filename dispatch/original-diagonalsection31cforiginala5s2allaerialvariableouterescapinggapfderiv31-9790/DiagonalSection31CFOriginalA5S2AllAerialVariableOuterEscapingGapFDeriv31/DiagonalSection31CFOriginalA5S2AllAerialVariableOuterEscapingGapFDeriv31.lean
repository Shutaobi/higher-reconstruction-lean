import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterEscapingGapSmooth31
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Batteries.Tactic.OpenPrivate

/-! The Fréchet derivative of the original two ordered escaping gaps
at (y,x,0). Changes in the real outer sites enter the horizontal
component. The original inner point enters only as the coefficient
of dr, with the opposite vertical sign in the reflected pair.
The derivative has no term in the tangential inner velocity. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

open private cf31A5OriginalUnqualifiedAerial_contDiff31
  from HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialUnqualifiedRawSmooth31

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

private theorem cf31A5OriginalVariableOuter_mulRadius_fderiv_zero31
    (f : CF31A5VariableOuterAmbient31 F → ℝ)
    (z v : CF31A5VariableOuterAmbient31 F) (hz : z.2.2 = 0)
    (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun z : CF31A5VariableOuterAmbient31 F => z.2.2 * f z) z v =
      v.2.2 * f z := by
  let W := CF31A5VariableOuterAmbient31 F
  let Y := CF31A5VariableOuterSites31 F
  let D := CF31A5PositiveAmbient31 F
  let X := CF31A5InnerAmbient31 F
  let L : W →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ X ℝ).comp
    (ContinuousLinearMap.snd ℝ Y D)
  have hL : HasFDerivAt (fun z : W => z.2.2) L z := L.hasFDerivAt
  change fderiv ℝ ((fun z : W => z.2.2) * f) z v = _
  rw [(hL.mul hf.hasFDerivAt).fderiv]
  simp [L,hz]
  change f z * v.2.2 = v.2.2 * f z
  exact mul_comm _ _

theorem cf31A5OriginalVariableOuterSignedGap_fderiv_zero31
    (s : Bool) (i : Fin (b+1)) (j : {j : Fin m // j ∉ F.grounds})
    (y : CF31A5VariableOuterSites31 F) (x : CF31A5InnerAmbient31 F)
    (v : CF31A5VariableOuterAmbient31 F) :
    let a := aerial x (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)
    fderiv ℝ (cf31A5OriginalVariableOuterSignedGap31 F ha hAll s i j) (y,(x,0)) v =
      (v.1 (cfRealExactGroundMark31 F) - v.1 (cfRealExactGroundOutside31 F j) + v.2.2*a.1,
        if s then -(v.2.2*a.2) else v.2.2*a.2) := by
  intro a₀
  let W := CF31A5VariableOuterAmbient31 F
  let Y := CF31A5VariableOuterSites31 F
  let D := CF31A5PositiveAmbient31 F
  let X := CF31A5InnerAmbient31 F
  let z : W := (y,(x,0))
  let a (q : W) := aerial q.2.1 (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)
  let L : Fin (m-F.grounds.card+1) → (W →L[ℝ] ℝ) := fun n =>
    (ContinuousLinearMap.proj n : Y →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ Y D)
  let Δ := L (cfRealExactGroundMark31 F) - L (cfRealExactGroundOutside31 F j)
  let d (q : W) := q.1 (cfRealExactGroundMark31 F) - q.1 (cfRealExactGroundOutside31 F j)
  let g (q : W) := q.2.2 * (a q).1
  let h (q : W) := q.2.2 * (a q).2
  have hd : HasFDerivAt d Δ z := Δ.hasFDerivAt
  have hx : ContDiff ℝ 1 (fun q : W => q.2.1) :=
    (contDiff_fst : ContDiff ℝ 1 (Prod.fst : D → X)).comp contDiff_snd
  have ha' : ContDiff ℝ 1 a :=
    (cf31A5OriginalUnqualifiedAerial_contDiff31 F
      (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll i)).comp hx
  have hrad : ContDiff ℝ 1 (fun q : W => q.2.2) :=
    (contDiff_snd : ContDiff ℝ 1 (Prod.snd : D → ℝ)).comp contDiff_snd
  have ha₁ : ContDiff ℝ 1 (fun q : W => (a q).1) := ha'.fst
  have ha₂ : ContDiff ℝ 1 (fun q : W => (a q).2) := ha'.snd
  have hgM : ContDiff ℝ 1 g := hrad.mul ha₁
  have hhM : ContDiff ℝ 1 h := hrad.mul ha₂
  have hgA : ContDiffAt ℝ 1 g z := hgM.contDiffAt
  have hhA : ContDiffAt ℝ 1 h z := hhM.contDiffAt
  have ha₁A : ContDiffAt ℝ 1 (fun q : W => (a q).1) z := ha₁.contDiffAt
  have ha₂A : ContDiffAt ℝ 1 (fun q : W => (a q).2) z := ha₂.contDiffAt
  have hg : DifferentiableAt ℝ g z := hgA.differentiableAt le_rfl
  have hh : DifferentiableAt ℝ h z := hhA.differentiableAt le_rfl
  have hg' : fderiv ℝ g z v = v.2.2*a₀.1 :=
    cf31A5OriginalVariableOuter_mulRadius_fderiv_zero31 F (fun q => (a q).1) z v rfl
      (ha₁A.differentiableAt le_rfl)
  have hh' : fderiv ℝ h z v = v.2.2*a₀.2 :=
    cf31A5OriginalVariableOuter_mulRadius_fderiv_zero31 F (fun q => (a q).2) z v rfl
      (ha₂A.differentiableAt le_rfl)
  have hD : Δ v = v.1 (cfRealExactGroundMark31 F) - v.1 (cfRealExactGroundOutside31 F j) := rfl
  have H := hd.add hg.hasFDerivAt
  cases s
  · have hp := H.prodMk hh.hasFDerivAt
    change fderiv ℝ (fun q : W => ((d + g) q,h q)) z v = (_,v.2.2*a₀.2)
    rw [hp.fderiv]
    apply Prod.ext
    · change Δ v + fderiv ℝ g z v = _
      rw [hD,hg']
    · exact hh'
  · have hp := H.prodMk hh.hasFDerivAt.neg
    change fderiv ℝ (fun q : W => ((d + g) q,(-h) q)) z v = (_,-(v.2.2*a₀.2))
    rw [hp.fderiv]
    apply Prod.ext
    · change Δ v + fderiv ℝ g z v = _
      rw [hD,hg']
    · exact congrArg (fun t : ℝ => -t) hh'

theorem cf31A5OriginalVariableOuterEscapingGaps_fderiv_zero31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (y : CF31A5VariableOuterSites31 F) (x : CF31A5InnerAmbient31 F)
    (v : CF31A5VariableOuterAmbient31 F) :
    let a := aerial x (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll e.val.1)
    let d := v.1 (cfRealExactGroundMark31 F) - v.1 (cfRealExactGroundOutside31 F j)
    (fderiv ℝ (fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll q.1 (cf31A5CodimDirectPair31 e) q.2)
        (y,(x,0)) v = (d+v.2.2*a.1,v.2.2*a.2)) ∧
    (fderiv ℝ (fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll q.1 (cf31A5CodimReflectedPair31 e) q.2)
        (y,(x,0)) v = (d+v.2.2*a.1,-(v.2.2*a.2))) := by
  intro a d
  constructor
  · rw [show (fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll q.1 (cf31A5CodimDirectPair31 e) q.2) =
      cf31A5OriginalVariableOuterSignedGap31 F ha hAll false e.val.1 j from
      funext (cf31A5OriginalVariableOuterDirectGap_read31 F ha hAll e j he)]
    exact cf31A5OriginalVariableOuterSignedGap_fderiv_zero31 F ha hAll false e.val.1 j y x v
  · rw [show (fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll q.1 (cf31A5CodimReflectedPair31 e) q.2) =
      cf31A5OriginalVariableOuterSignedGap31 F ha hAll true e.val.1 j from
      funext (cf31A5OriginalVariableOuterReflectedGap_read31 F ha hAll e j he)]
    exact cf31A5OriginalVariableOuterSignedGap_fderiv_zero31 F ha hAll true e.val.1 j y x v

#print axioms cf31A5OriginalVariableOuterSignedGap_fderiv_zero31
#print axioms cf31A5OriginalVariableOuterEscapingGaps_fderiv_zero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
