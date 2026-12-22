import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The exact transition from the two-real-point gauge (0,1) to
the frozen first-aerial gauge (i), in original increasing ground-slot
order. Its Jacobian determinant is b⁻³, so no orientation sign changes
when the actual collar is compared with the printed CF measure. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoGroundGaugeToAerial31 (z : ℝ × ℝ) : ℝ × ℝ :=
  (-z.1/z.2,(1-z.1)/z.2)

theorem cf31COneTwoGroundGaugeToAerial_columns31 (a b : ℝ) (hb : b ≠ 0) :
    let L := fderiv ℝ cf31COneTwoGroundGaugeToAerial31 (a,b)
    L (1,0) = (-1/b,-1/b) ∧ L (0,1) = (a/b^2,(a-1)/b^2) := by
  intro L
  let p : ℝ × ℝ := (a,b)
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hX : HasFDerivAt (fun q : ℝ × ℝ => q.1) X p := hasFDerivAt_fst
  have hY : HasFDerivAt (fun q : ℝ × ℝ => q.2) Y p := hasFDerivAt_snd
  have h₁ : HasFDerivAt (fun _ : ℝ × ℝ => (1:ℝ)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) p :=
    hasFDerivAt_const (1:ℝ) p
  have hI : HasDerivAt (fun x : ℝ => x⁻¹) (-(b^2)⁻¹) b := hasDerivAt_inv hb
  have h' := hI.hasFDerivAt.comp p hY
  have hInv : HasFDerivAt (fun q : ℝ × ℝ => q.2⁻¹) (-(b^2)⁻¹ • Y) p := by
    have eq : ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(b^2)⁻¹)).comp Y) =
        (-(b^2)⁻¹ : ℝ) • Y := by
      apply ContinuousLinearMap.ext
      intro q
      change (Y q)*(-(b^2)⁻¹) = (-(b^2)⁻¹)*(Y q)
      exact mul_comm _ _
    rw [eq] at h'
    exact h' 
  have h := (hX.neg.fun_mul hInv).prodMk ((h₁.sub hX).fun_mul hInv)
  have hF : (fun q : ℝ × ℝ => (-q.1*q.2⁻¹,(1-q.1)*q.2⁻¹)) =
      cf31COneTwoGroundGaugeToAerial31 := by
    funext q
    exact Prod.ext (div_eq_mul_inv _ _).symm (div_eq_mul_inv _ _).symm
  change HasFDerivAt (fun q : ℝ × ℝ => (-q.1*q.2⁻¹,(1-q.1)*q.2⁻¹)) _ p at h
  rw [hF] at h
  have e := h.fderiv
  change L = _ at e
  rw [e]
  constructor
  · apply Prod.ext
    · change -a * (-(b^2)⁻¹*0) + b⁻¹*(-1) = -1/b
      simp only [mul_zero,zero_add,div_eq_mul_inv]
      ring
    · change (1-a) * (-(b^2)⁻¹*0) + b⁻¹*(0-1) = -1/b
      simp only [mul_zero,zero_add,zero_sub,div_eq_mul_inv]
      ring
  · apply Prod.ext
    · change -a * (-(b^2)⁻¹*1) + b⁻¹*(-0) = a/b^2
      simp only [mul_one,neg_zero,mul_zero,add_zero,div_eq_mul_inv,neg_mul_neg]
    · change (1-a) * (-(b^2)⁻¹*1) + b⁻¹*(0-0) = (a-1)/b^2
      simp only [mul_one,sub_self,mul_zero,add_zero,div_eq_mul_inv]
      ring

theorem cf31COneTwoGroundGaugeToAerial_det31 (a b : ℝ) (hb : b ≠ 0) :
    let L := fderiv ℝ cf31COneTwoGroundGaugeToAerial31 (a,b)
    (!![(L (1,0)).1,(L (0,1)).1;(L (1,0)).2,(L (0,1)).2] : Matrix (Fin 2) (Fin 2) ℝ).det =
      1/b^3 := by
  intro L
  obtain ⟨e₁,e₂⟩ := cf31COneTwoGroundGaugeToAerial_columns31 a b hb
  change L (1,0) = _ at e₁
  change L (0,1) = _ at e₂
  rw [e₁,e₂,Matrix.det_fin_two_of]
  field_simp [hb] <;> ring

theorem cf31COneTwoGroundGaugeToAerial_det_pos31 (a b : ℝ) (hb : 0 < b) :
    let L := fderiv ℝ cf31COneTwoGroundGaugeToAerial31 (a,b)
    0 < (!![(L (1,0)).1,(L (0,1)).1;(L (1,0)).2,(L (0,1)).2] :
      Matrix (Fin 2) (Fin 2) ℝ).det := by
  intro L
  have h := cf31COneTwoGroundGaugeToAerial_det31 a b hb.ne'
  change (!![(L (1,0)).1,(L (0,1)).1;(L (1,0)).2,(L (0,1)).2] : Matrix (Fin 2) (Fin 2) ℝ).det =
    1/b^3 at h
  rw [h]
  exact div_pos zero_lt_one (pow_pos hb 3)

#print axioms cf31COneTwoGroundGaugeToAerial_columns31
#print axioms cf31COneTwoGroundGaugeToAerial_det31
#print axioms cf31COneTwoGroundGaugeToAerial_det_pos31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
