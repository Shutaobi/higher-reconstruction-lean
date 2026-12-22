import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoSelectedAnglePhaseCompatibility31
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The single original boundary edge row on the chosen invariant
triple. Its ambient representative is already tied to the actual
native phase on the original collar. Increasing angular coordinate
has positive normalized dArg, and the r=0 outward-first chart
orientation changes that sign once. No global Stokes step or
compact-integral equality is asserted in this module. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

private theorem cf31COneTwoGroundPhaseRational_circleDerivative31
    (U V : ℝ → ℝ) (θ u' v' : ℝ) (hu : HasDerivAt U u' θ) (hv : HasDerivAt V v' θ)
    (h : 0 < U θ*U θ+V θ*V θ) :
    let Φ := fun t : ℝ => cf31COneTwoGroundPhaseRational31 (U t) (V t)
    cf31CircleForm (Φ θ) (deriv (fun t => (Φ t).1) θ,deriv (fun t => (Φ t).2) θ) =
      2*(U θ*v'-V θ*u')/(U θ*U θ+V θ*V θ) := by
  intro Φ
  let u := U θ
  let v := V θ
  let d := u*u+v*v
  let a := u*u-v*v
  let b := 2*u*v
  let D (t : ℝ) := U t*U t+V t*V t
  let A (t : ℝ) := U t*U t-V t*V t
  let B (t : ℝ) := 2*U t*V t
  let dd := u'*u+u*u'+(v'*v+v*v')
  let da := u'*u+u*u'-(v'*v+v*v')
  let db := (2*u')*v+(2*u)*v'
  have hd : HasDerivAt D dd θ := (hu.mul hu).add (hv.mul hv)
  have ha : HasDerivAt A da θ := (hu.mul hu).sub (hv.mul hv)
  have hb : HasDerivAt B db θ := (hu.const_mul (2:ℝ)).mul hv
  have ed : D θ ≠ 0 := h.ne'
  have h1 : HasDerivAt (fun t => (Φ t).1) ((da*d-a*dd)/d^2) θ := ha.div hd ed
  have h2 : HasDerivAt (fun t => (Φ t).2) ((db*d-b*dd)/d^2) θ := hb.div hd ed
  rw [h1.deriv,h2.deriv]
  change (a/d)*((db*d-b*dd)/d^2)-(b/d)*((da*d-a*dd)/d^2) =
    2*(u*v'-v*u')/d
  have hdn : d ≠ 0 := h.ne'
  field_simp [hdn]
  dsimp only [a,b,d,dd,da,db]
  ring

theorem cf31COneTwoSelectedAnglePhase_circleTangent31 (r θ : ℝ) :
    let Φ := fun t : ℝ => cf31COneTwoSelectedAnglePhase31 (r,t)
    let u := cf31COneTwoCollarEllipseU31 θ
    let v := cf31COneTwoCollarEllipseV31 θ
    cf31CircleForm (Φ θ) (deriv (fun t => (Φ t).1) θ,deriv (fun t => (Φ t).2) θ) =
      2*(Real.sqrt (3/2:ℝ)*Real.sqrt (1/2:ℝ))/(u*u+v*v) := by
  intro Φ u v
  let A := Real.sqrt (3/2:ℝ)
  let B := Real.sqrt (1/2:ℝ)
  have hU : HasDerivAt cf31COneTwoCollarEllipseU31 (A*(-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul A
  have hV : HasDerivAt cf31COneTwoCollarEllipseV31 (B*Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul B
  have hm : (2/3:ℝ)*u^2+2*v^2=1 := cf31COneTwoCollarEllipseMoment31 θ
  have hp : 0 < u*u+v*v := by nlinarith only [hm,sq_nonneg u,sq_nonneg v]
  have hd := cf31COneTwoGroundPhaseRational_circleDerivative31
    cf31COneTwoCollarEllipseU31 cf31COneTwoCollarEllipseV31 θ _ _ hU hV hp
  refine hd.trans ?_
  apply congrArg (fun x : ℝ => x/(u*u+v*v))
  change 2*((A*Real.cos θ)*(B*Real.cos θ)-(B*Real.sin θ)*(A*(-Real.sin θ))) = 2*(A*B)
  calc
    _ = 2*(A*B)*((Real.sin θ)^2+(Real.cos θ)^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

/-- Literal normalized circle coefficient, evaluated on the chosen
facet with the outward-first orientation inherited from the same
positive interior ordered chart. The \(2\pi\) factor occurs once. -/
theorem cf31COneTwoSelectedAnglePhase_outwardNormalized31 (θ : ℝ) :
    let Φ := fun t : ℝ => cf31COneTwoSelectedAnglePhase31 (0,t)
    let u := cf31COneTwoCollarEllipseU31 θ
    let v := cf31COneTwoCollarEllipseV31 θ
    -(cf31CircleForm (Φ θ) (deriv (fun t => (Φ t).1) θ,deriv (fun t => (Φ t).2) θ) /
      (2*Real.pi)) =
      -(2*(Real.sqrt (3/2:ℝ)*Real.sqrt (1/2:ℝ))/(u*u+v*v)/(2*Real.pi)) := by
  intro Φ u v
  exact congrArg (fun d : ℝ => -(d/(2*Real.pi))) (cf31COneTwoSelectedAnglePhase_circleTangent31 0 θ)

#print axioms cf31COneTwoSelectedAnglePhase_circleTangent31
#print axioms cf31COneTwoSelectedAnglePhase_outwardNormalized31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
