import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoCollarAngleJacobian31
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The same genuine half-ellipse of the original invariant triple,
with its interval parametrization. A continuous inverse suffices here;
its local smooth versions at the two endpoints must use the vertical
component (never an ambient derivative of arccos at ±1). -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoClosedHalfEllipse31 : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ (2/3:ℝ)*p.1^2+2*p.2^2=1}

def cf31COneTwoAngleInterval31 : Set ℝ := Set.Icc 0 Real.pi

def cf31COneTwoAngleEllipse31 (θ : ℝ) : ℝ × ℝ :=
  (cf31COneTwoCollarEllipseU31 θ,cf31COneTwoCollarEllipseV31 θ)

def cf31COneTwoEllipseAngle31 (p : ℝ × ℝ) : ℝ :=
  Real.arccos (p.1/Real.sqrt (3/2:ℝ))

theorem cf31COneTwoAngleEllipse_mem31 (θ : ℝ) (hθ : θ ∈ cf31COneTwoAngleInterval31) :
    cf31COneTwoAngleEllipse31 θ ∈ cf31COneTwoClosedHalfEllipse31 := by
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) hs, cf31COneTwoCollarEllipseMoment31 θ⟩

theorem cf31COneTwoEllipseAngle_mem31 (p : ℝ × ℝ) :
    cf31COneTwoEllipseAngle31 p ∈ cf31COneTwoAngleInterval31 :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem cf31COneTwoEllipseAngle_left31 (θ : ℝ) (hθ : θ ∈ cf31COneTwoAngleInterval31) :
    cf31COneTwoEllipseAngle31 (cf31COneTwoAngleEllipse31 θ) = θ := by
  have hA : Real.sqrt (3/2:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have e : Real.sqrt (3/2:ℝ)*Real.cos θ/Real.sqrt (3/2:ℝ) = Real.cos θ := by
    rw [mul_comm (Real.sqrt (3/2:ℝ)) (Real.cos θ)]
    exact mul_div_cancel_right₀ (Real.cos θ) hA
  change Real.arccos (Real.sqrt (3/2:ℝ)*Real.cos θ/Real.sqrt (3/2:ℝ)) = θ
  rw [e,Real.arccos_cos hθ.1 hθ.2]

theorem cf31COneTwoEllipseAngle_right31 (p : ℝ × ℝ)
    (hp : p ∈ cf31COneTwoClosedHalfEllipse31) :
    cf31COneTwoAngleEllipse31 (cf31COneTwoEllipseAngle31 p) = p := by
  let A := Real.sqrt (3/2:ℝ)
  let θ := cf31COneTwoEllipseAngle31 p
  have hA : 0 < A := Real.sqrt_pos.mpr (by norm_num)
  have hA2 : A^2 = (3/2:ℝ) := Real.sq_sqrt (by norm_num)
  have hM : (2/3:ℝ)*p.1^2+2*p.2^2=1 := hp.2
  have hSq : p.1^2 ≤ A^2 := by
    rw [hA2]
    nlinarith only [hM,sq_nonneg p.2]
  have hL : -A ≤ p.1 := by
    by_contra! hn
    have hprod := mul_pos (sub_pos.mpr (show p.1 < -A from hn))
      (sub_pos.mpr (show p.1 < A from lt_trans hn (by linarith only [hA])))
    nlinarith only [hSq,hprod]
  have hR : p.1 ≤ A := by
    by_contra! hn
    have hprod := mul_pos (sub_pos.mpr hn) (add_pos (lt_trans hA hn) hA)
    nlinarith only [hSq,hprod]
  have hCos : Real.cos θ = p.1/A :=
    Real.cos_arccos ((le_div_iff₀ hA).mpr (by simpa only [neg_one_mul] using hL))
      ((div_le_iff₀ hA).mpr (by simpa only [one_mul] using hR))
  have hU : cf31COneTwoCollarEllipseU31 θ = p.1 := by
    change A*Real.cos θ = p.1
    calc
      _ = (p.1/A)*A := by rw [hCos,mul_comm]
      _ = p.1 := div_mul_cancel₀ _ hA.ne'
  have hθ := cf31COneTwoEllipseAngle_mem31 p
  have hV : 0 ≤ cf31COneTwoCollarEllipseV31 θ :=
    (cf31COneTwoAngleEllipse_mem31 θ hθ).1
  have hVeq : (cf31COneTwoCollarEllipseV31 θ)^2 = p.2^2 := by
    have hr := cf31COneTwoCollarEllipseMoment31 θ
    rw [hU] at hr
    nlinarith only [hM,hr]
  have hV' : cf31COneTwoCollarEllipseV31 θ = p.2 := by
    have es := congrArg Real.sqrt hVeq
    rwa [Real.sqrt_sq hV,Real.sqrt_sq hp.1] at es
  exact Prod.ext hU hV'

def cf31COneTwoHalfEllipseHomeomorph31 :
    (cf31COneTwoAngleInterval31) ≃ₜ (cf31COneTwoClosedHalfEllipse31) where
  toFun θ := ⟨cf31COneTwoAngleEllipse31 θ.val,cf31COneTwoAngleEllipse_mem31 θ.val θ.property⟩
  invFun p := ⟨cf31COneTwoEllipseAngle31 p.val,cf31COneTwoEllipseAngle_mem31 p.val⟩
  left_inv θ := Subtype.ext (cf31COneTwoEllipseAngle_left31 θ.val θ.property)
  right_inv p := Subtype.ext (cf31COneTwoEllipseAngle_right31 p.val p.property)
  continuous_toFun := by
    have h : Continuous cf31COneTwoAngleEllipse31 :=
      (continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)
    exact (h.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : Continuous cf31COneTwoEllipseAngle31 :=
      Real.continuous_arccos.comp (continuous_fst.div_const (Real.sqrt (3/2:ℝ)))
    exact (h.comp continuous_subtype_val).subtype_mk _

#print axioms cf31COneTwoAngleEllipse_mem31
#print axioms cf31COneTwoEllipseAngle_left31
#print axioms cf31COneTwoEllipseAngle_right31
#print axioms cf31COneTwoHalfEllipseHomeomorph31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
