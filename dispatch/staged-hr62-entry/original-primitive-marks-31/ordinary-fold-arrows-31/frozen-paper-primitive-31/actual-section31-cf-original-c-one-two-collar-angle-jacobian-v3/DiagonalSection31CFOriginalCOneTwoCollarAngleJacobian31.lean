import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoCollarRadialDerivative31
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A continuous angle parameter on the genuine invariant half-ellipse
gives ambient smooth coordinates even at its endpoints. The two
columns below are derivatives of the literal coordinate lines in the
same original ground gauge. No radius-zero derivative of the collapsed
open gauge is treated as a chart inverse. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoCollarEllipseU31 (θ : ℝ) : ℝ := Real.sqrt (3/2:ℝ)*Real.cos θ

def cf31COneTwoCollarEllipseV31 (θ : ℝ) : ℝ := Real.sqrt (1/2:ℝ)*Real.sin θ

theorem cf31COneTwoCollarEllipseMoment31 (θ : ℝ) :
    (2/3:ℝ)*(cf31COneTwoCollarEllipseU31 θ)^2 +
      2*(cf31COneTwoCollarEllipseV31 θ)^2 = 1 := by
  unfold cf31COneTwoCollarEllipseU31 cf31COneTwoCollarEllipseV31
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  calc
    _ = (Real.sin θ)^2+(Real.cos θ)^2 := by ring
    _ = 1 := Real.sin_sq_add_cos_sq θ

def cf31COneTwoCollarAngleTau31 (s r θ : ℝ) : ℝ :=
  cf31COneTwoCollarTau31 s r (cf31COneTwoCollarEllipseU31 θ)

def cf31COneTwoCollarGroundGauge31 (s j : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let τ := cf31COneTwoCollarAngleTau31 s z.1 z.2
  (j+τ*cf31COneTwoCollarEllipseU31 z.2,τ*cf31COneTwoCollarEllipseV31 z.2)

/-- The first actual coordinate derivative. The second row uses the
same unremoved aerial label, not a Jacobian of a forgetting map. -/
theorem cf31COneTwoCollarGroundGauge_radial31 (s j r θ : ℝ)
    (hr : r^2 < 1) (hD : cf31COneTwoCollarOnEllipseD31 s r (cf31COneTwoCollarEllipseU31 θ) ≠ 0) :
    HasDerivAt (fun t : ℝ => (cf31COneTwoCollarGroundGauge31 s j (t,θ)).1)
      ((2/(cf31COneTwoCollarQ31 r*(cf31COneTwoCollarOnEllipseD31 s r
        (cf31COneTwoCollarEllipseU31 θ))^2))*cf31COneTwoCollarEllipseU31 θ) r ∧
    HasDerivAt (fun t : ℝ => (cf31COneTwoCollarGroundGauge31 s j (t,θ)).2)
      ((2/(cf31COneTwoCollarQ31 r*(cf31COneTwoCollarOnEllipseD31 s r
        (cf31COneTwoCollarEllipseU31 θ))^2))*cf31COneTwoCollarEllipseV31 θ) r := by
  have h := cf31COneTwoCollarTau_hasDeriv31 s r (cf31COneTwoCollarEllipseU31 θ) hr hD
  constructor
  · simpa only [cf31COneTwoCollarGroundGauge31, cf31COneTwoCollarAngleTau31, zero_add] using
      (hasDerivAt_const r j).add (h.mul_const (cf31COneTwoCollarEllipseU31 θ))
  · simpa only [cf31COneTwoCollarGroundGauge31, cf31COneTwoCollarAngleTau31] using
      h.mul_const (cf31COneTwoCollarEllipseV31 θ)

theorem cf31COneTwoCollarGroundGauge_angular31 (s j r θ : ℝ) (dτ : ℝ)
    (hτ : HasDerivAt (cf31COneTwoCollarAngleTau31 s r) dτ θ) :
    HasDerivAt (fun t : ℝ => (cf31COneTwoCollarGroundGauge31 s j (r,t)).1)
      (dτ*cf31COneTwoCollarEllipseU31 θ+
        cf31COneTwoCollarAngleTau31 s r θ*(Real.sqrt (3/2:ℝ)*(-Real.sin θ))) θ ∧
    HasDerivAt (fun t : ℝ => (cf31COneTwoCollarGroundGauge31 s j (r,t)).2)
      (dτ*cf31COneTwoCollarEllipseV31 θ+
        cf31COneTwoCollarAngleTau31 s r θ*(Real.sqrt (1/2:ℝ)*Real.cos θ)) θ := by
  have hu : HasDerivAt cf31COneTwoCollarEllipseU31 (Real.sqrt (3/2:ℝ)*(-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul _
  have hv : HasDerivAt cf31COneTwoCollarEllipseV31 (Real.sqrt (1/2:ℝ)*Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul _
  refine ⟨?_,hτ.mul hv⟩
  simpa only [zero_add] using (hasDerivAt_const θ j).add (hτ.mul hu)

theorem cf31COneTwoCollarAngleTau_differentiableAt31 (s r θ : ℝ)
    (hD : cf31COneTwoCollarOnEllipseD31 s r (cf31COneTwoCollarEllipseU31 θ) ≠ 0) :
    DifferentiableAt ℝ (cf31COneTwoCollarAngleTau31 s r) θ := by
  have hu : DifferentiableAt ℝ cf31COneTwoCollarEllipseU31 θ :=
    ((Real.hasDerivAt_cos θ).const_mul (Real.sqrt (3/2:ℝ))).differentiableAt
  have hD' : DifferentiableAt ℝ (fun t => cf31COneTwoCollarOnEllipseD31 s r
      (cf31COneTwoCollarEllipseU31 t)) θ := by
    simpa only [cf31COneTwoCollarOnEllipseD31] using
      (((hasDerivAt_const θ (2/3:ℝ)).differentiableAt).mul
        ((((hasDerivAt_const θ (-s)).differentiableAt).mul
          (((hasDerivAt_const θ r).differentiableAt).mul hu)).add
          ((hasDerivAt_const θ (cf31COneTwoCollarQ31 r)).differentiableAt)))
  simpa only [cf31COneTwoCollarAngleTau31, cf31COneTwoCollarTau31] using
    ((hasDerivAt_const θ r).differentiableAt).div hD' hD

def cf31COneTwoCollarJacobian31 (s j r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (fun t : ℝ => (cf31COneTwoCollarGroundGauge31 s j (t,θ)).1) r,
      deriv (fun t : ℝ => (cf31COneTwoCollarGroundGauge31 s j (r,t)).1) θ;
      deriv (fun t : ℝ => (cf31COneTwoCollarGroundGauge31 s j (t,θ)).2) r,
      deriv (fun t : ℝ => (cf31COneTwoCollarGroundGauge31 s j (r,t)).2) θ]

/-- With inward radius first and increasing half-ellipse angle second,
the exact pullback of da ∧ db has this coefficient. At the face it
vanishes only because the open coordinates blow down the triple, not
because the ambient collar loses its own scale direction. -/
theorem cf31COneTwoCollarJacobian_det31 (s j r θ : ℝ)
    (hr : r^2 < 1) (hD : cf31COneTwoCollarOnEllipseD31 s r (cf31COneTwoCollarEllipseU31 θ) ≠ 0) :
    (cf31COneTwoCollarJacobian31 s j r θ).det =
      (2/(cf31COneTwoCollarQ31 r*(cf31COneTwoCollarOnEllipseD31 s r
        (cf31COneTwoCollarEllipseU31 θ))^2))*
        cf31COneTwoCollarAngleTau31 s r θ*(Real.sqrt (3/2:ℝ)*Real.sqrt (1/2:ℝ)) := by
  let d := deriv (cf31COneTwoCollarAngleTau31 s r) θ
  have hd : HasDerivAt (cf31COneTwoCollarAngleTau31 s r) d θ :=
    (cf31COneTwoCollarAngleTau_differentiableAt31 s r θ hD).hasDerivAt
  obtain ⟨ha,hb⟩ := cf31COneTwoCollarGroundGauge_radial31 s j r θ hr hD
  obtain ⟨hc,he⟩ := cf31COneTwoCollarGroundGauge_angular31 s j r θ d hd
  unfold cf31COneTwoCollarJacobian31
  rw [Matrix.det_fin_two_of,ha.deriv,hb.deriv,hc.deriv,he.deriv]
  let A := Real.sqrt (3/2:ℝ)
  let B := Real.sqrt (1/2:ℝ)
  let τ := cf31COneTwoCollarAngleTau31 s r θ
  let t := 2/(cf31COneTwoCollarQ31 r*(cf31COneTwoCollarOnEllipseD31 s r
    (cf31COneTwoCollarEllipseU31 θ))^2)
  change t*(A*Real.cos θ)*(d*(B*Real.sin θ)+τ*(B*Real.cos θ)) -
      (d*(A*Real.cos θ)+τ*(A*(-Real.sin θ)))* (t*(B*Real.sin θ)) = t*τ*(A*B)
  calc
    _ = t*τ*(A*B)*((Real.sin θ)^2+(Real.cos θ)^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem cf31COneTwoCollarJacobian_pos31 (s j r θ : ℝ) (hR : 0 < r)
    (hr : r^2 < 1) (hD : 0 < cf31COneTwoCollarOnEllipseD31 s r (cf31COneTwoCollarEllipseU31 θ)) :
    0 < (cf31COneTwoCollarJacobian31 s j r θ).det := by
  rw [cf31COneTwoCollarJacobian_det31 s j r θ hr hD.ne']
  have hτ : 0 < cf31COneTwoCollarAngleTau31 s r θ := div_pos hR hD
  have hd : 0 < 2/(cf31COneTwoCollarQ31 r*(cf31COneTwoCollarOnEllipseD31 s r
      (cf31COneTwoCollarEllipseU31 θ))^2) := by
    rw [← (cf31COneTwoCollarTau_hasDeriv31 s r _ hr hD.ne').deriv]
    exact cf31COneTwoCollarTau_deriv_pos31 s r _ hr hD
  exact mul_pos (mul_pos hd hτ) (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num)))

/-- Joint smoothness on the actual positive-root branch. This includes
r=0; no positivity of H or interior-only first-aerial gauge is needed
for the real ground-gauge map itself. -/
theorem cf31COneTwoCollarGroundGauge_contDiffAt31 (s j r θ : ℝ)
    (hr : r^2 < 1) (hD : cf31COneTwoCollarOnEllipseD31 s r (cf31COneTwoCollarEllipseU31 θ) ≠ 0) :
    ContDiffAt ℝ ⊤ (cf31COneTwoCollarGroundGauge31 s j) (r,θ) := by
  let z : ℝ × ℝ := (r,θ)
  let g (p : ℝ × ℝ) := 3*(1-p.1^2)
  have hf : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hg : ContDiff ℝ ⊤ g := contDiff_const.mul (contDiff_const.sub (hf.pow 2))
  let O : Set (ℝ × ℝ) := {p | 0 < g p}
  have hzO : z ∈ O := mul_pos (by norm_num) (sub_pos.mpr hr)
  have hO : IsOpen O := isOpen_lt continuous_const hg.continuous
  have hQg : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => Real.sqrt (g p)) O :=
    hg.contDiffOn.sqrt (fun p hp => (show 0 < g p from hp).ne')
  have hQ : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => cf31COneTwoCollarQ31 p.1) z :=
    hQg.contDiffAt (hO.mem_nhds hzO)
  have hU : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => cf31COneTwoCollarEllipseU31 p.2) :=
    contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)
  have hV : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => cf31COneTwoCollarEllipseV31 p.2) :=
    contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)
  have hs : ContDiffAt ℝ ⊤ (fun _ : ℝ × ℝ => -s) z := contDiff_const.contDiffAt
  have hc : ContDiffAt ℝ ⊤ (fun _ : ℝ × ℝ => (2/3:ℝ)) z := contDiff_const.contDiffAt
  have hD' : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => cf31COneTwoCollarOnEllipseD31 s p.1
      (cf31COneTwoCollarEllipseU31 p.2)) z :=
    hc.mul ((hs.mul (hf.contDiffAt.mul hU.contDiffAt)).add hQ)
  have hτ : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => cf31COneTwoCollarAngleTau31 s p.1 p.2) z :=
    hf.contDiffAt.div hD' hD
  have hj : ContDiffAt ℝ ⊤ (fun _ : ℝ × ℝ => j) z := contDiff_const.contDiffAt
  exact (hj.add (hτ.mul hU.contDiffAt)).prodMk (hτ.mul hV.contDiffAt)

/-- Read the matrix above on the true ambient derivative. This excludes
a substitution of one-dimensional line derivatives where they are not
the columns of a differentiable original chart map. -/
theorem cf31COneTwoCollarJacobian_fderivColumns31 (s j r θ : ℝ)
    (hr : r^2 < 1) (hD : cf31COneTwoCollarOnEllipseD31 s r (cf31COneTwoCollarEllipseU31 θ) ≠ 0) :
    let L := fderiv ℝ (cf31COneTwoCollarGroundGauge31 s j) (r,θ)
    (!![(L (1,0)).1, (L (0,1)).1; (L (1,0)).2, (L (0,1)).2] : Matrix (Fin 2) (Fin 2) ℝ) =
      cf31COneTwoCollarJacobian31 s j r θ := by
  intro L
  let F := cf31COneTwoCollarGroundGauge31 s j
  have hF : HasFDerivAt F L (r,θ) :=
    ((cf31COneTwoCollarGroundGauge_contDiffAt31 s j r θ hr hD).differentiableAt le_top).hasFDerivAt
  have hR : HasDerivAt (fun t : ℝ => (t,θ)) ((1,0) : ℝ × ℝ) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
  have hT : HasDerivAt (fun t : ℝ => (r,t)) ((0,1) : ℝ × ℝ) θ :=
    (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
  have hFr : HasDerivAt (fun t : ℝ => F (t,θ)) (L (1,0)) r :=
    HasFDerivAt.comp_hasDerivAt_of_eq r hF hR rfl
  have hFt : HasDerivAt (fun t : ℝ => F (r,t)) (L (0,1)) θ :=
    HasFDerivAt.comp_hasDerivAt_of_eq θ hF hT rfl
  have ar := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt r hFr).deriv
  have br := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt r hFr).deriv
  have ae := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt θ hFt).deriv
  have bt := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt θ hFt).deriv
  change deriv (fun t : ℝ => (F (t,θ)).1) r = (L (1,0)).1 at ar
  change deriv (fun t : ℝ => (F (t,θ)).2) r = (L (1,0)).2 at br
  change deriv (fun t : ℝ => (F (r,t)).1) θ = (L (0,1)).1 at ae
  change deriv (fun t : ℝ => (F (r,t)).2) θ = (L (0,1)).2 at bt
  unfold cf31COneTwoCollarJacobian31
  change _ = (!![deriv (fun t : ℝ => (F (t,θ)).1) r,deriv (fun t : ℝ => (F (r,t)).1) θ;
    deriv (fun t : ℝ => (F (t,θ)).2) r,deriv (fun t : ℝ => (F (r,t)).2) θ] : Matrix (Fin 2) (Fin 2) ℝ)
  rw [ar,br,ae,bt]

#print axioms cf31COneTwoCollarGroundGauge_contDiffAt31
#print axioms cf31COneTwoCollarJacobian_fderivColumns31
#print axioms cf31COneTwoCollarEllipseMoment31
#print axioms cf31COneTwoCollarGroundGauge_radial31
#print axioms cf31COneTwoCollarGroundGauge_angular31
#print axioms cf31COneTwoCollarJacobian_det31
#print axioms cf31COneTwoCollarJacobian_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
