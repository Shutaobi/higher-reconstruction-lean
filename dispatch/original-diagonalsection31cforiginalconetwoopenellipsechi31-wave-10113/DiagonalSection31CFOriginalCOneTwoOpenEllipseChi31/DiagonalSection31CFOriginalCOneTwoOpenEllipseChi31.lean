import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.NormNum

/-! For either native half-ellipse the open facet is read in the
literal first-aerial factor coordinate χ, not its angular parameter.
The inverse is only a rescaling of the two existing native coordinates.
The two faces therefore have the same real parameter line despite
their different native moments. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

def cf31COneTwoOpenEllipse31 (a : ℝ) : Set (ℝ × ℝ) :=
  {y | 0 < y.2 ∧ a*y.1^2+2*y.2^2=1}

def cf31COneTwoOpenEllipseRadius31 (a x : ℝ) : ℝ :=
  Real.sqrt (a*x^2+2)

private theorem cf31COneTwoOpenEllipseRadius_pos31 {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    0 < cf31COneTwoOpenEllipseRadius31 a x :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (mul_nonneg ha (sq_nonneg x)) (by norm_num))

private theorem cf31COneTwoOpenEllipseRadius_sq31 {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    (cf31COneTwoOpenEllipseRadius31 a x)^2 = a*x^2+2 :=
  Real.sq_sqrt (add_nonneg (mul_nonneg ha (sq_nonneg x)) (by norm_num))

private def cf31COneTwoOpenEllipseFromChi31 {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    cf31COneTwoOpenEllipse31 a := by
  let q := cf31COneTwoOpenEllipseRadius31 a x
  have hq : 0 < q := cf31COneTwoOpenEllipseRadius_pos31 ha x
  refine ⟨(-x/q,1/q),one_div_pos.mpr hq,?_⟩
  change a*(-x/q)^2+2*(1/q)^2=1
  have e : q^2 = a*x^2+2 := cf31COneTwoOpenEllipseRadius_sq31 ha x
  calc
    _ = (a*x^2+2)/q^2 := by
      rw [div_pow (-x) q,div_pow (1:ℝ) q,neg_sq,one_pow,
        ← mul_div_assoc a (x^2) (q^2),← mul_div_assoc (2:ℝ) 1 (q^2),← add_div,mul_one]
    _ = 1 := by rw [← e,div_self (pow_ne_zero 2 hq.ne')]

private theorem cf31COneTwoOpenEllipse_normal31 {a : ℝ} (_ha : 0 ≤ a)
    (y : cf31COneTwoOpenEllipse31 a) :
    cf31COneTwoOpenEllipseRadius31 a (-y.val.1/y.val.2) = y.val.2⁻¹ := by
  let u := y.val.1
  let v := y.val.2
  have hv : 0 < v := y.property.1
  have hm : a*u^2+2*v^2=1 := y.property.2
  have e : a*(-u/v)^2+2 = (v⁻¹)^2 := by
    rw [div_pow,neg_sq,inv_pow,← mul_div_assoc]
    rw [← one_div (v^2)]
    apply (eq_div_iff (pow_ne_zero 2 hv.ne')).2
    rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hv.ne')]
    exact hm
  change Real.sqrt (a*(-u/v)^2+2)=v⁻¹
  rw [e,Real.sqrt_sq (inv_nonneg.mpr hv.le)]

private def cf31COneTwoOpenEllipseHomeomorph31 {a : ℝ} (ha : 0 ≤ a) :
    (cf31COneTwoOpenEllipse31 a) ≃ₜ ℝ where
  toFun y := -y.val.1/y.val.2
  invFun := cf31COneTwoOpenEllipseFromChi31 ha
  left_inv y := by
    apply Subtype.ext
    change (-(-y.val.1/y.val.2)/cf31COneTwoOpenEllipseRadius31 a (-y.val.1/y.val.2),
      1/cf31COneTwoOpenEllipseRadius31 a (-y.val.1/y.val.2))=y.val
    rw [cf31COneTwoOpenEllipse_normal31 ha y]
    have hv := y.property.1.ne'
    apply Prod.ext
    · change -(-y.val.1/y.val.2)/y.val.2⁻¹ = y.val.1
      rw [show -(-y.val.1/y.val.2) = y.val.1/y.val.2 by rw [← neg_div, neg_neg], div_inv_eq_mul]
      exact div_mul_cancel₀ _ hv
    · change 1/y.val.2⁻¹ = y.val.2
      rw [one_div,inv_inv]
  right_inv x := by
    let q := cf31COneTwoOpenEllipseRadius31 a x
    have hq : q ≠ 0 := (cf31COneTwoOpenEllipseRadius_pos31 ha x).ne'
    change -(-x/q)/(1/q)=x
    rw [show -(-x/q) = x/q by rw [← neg_div, neg_neg]]
    field_simp [hq]
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).neg.div
    (continuous_snd.comp continuous_subtype_val) (fun x => x.property.1.ne')
  continuous_invFun := by
    let q := cf31COneTwoOpenEllipseRadius31 a
    have hq : Continuous q :=
      Real.continuous_sqrt.comp ((continuous_const.mul (continuous_id.pow 2)).add continuous_const)
    have hn (x : ℝ) : q x ≠ 0 := (cf31COneTwoOpenEllipseRadius_pos31 ha x).ne'
    exact ((continuous_id.neg.div hq hn).prodMk (continuous_const.div hq hn)).subtype_mk _

/-- Both exact native parameter lines, with their two different
centering moments. This is only the coordinate change used by the
native inverse charts below, not a boundary parametrization by itself. -/
def cf31COneTwoGroundOpenEllipseChi31 :
    (cf31COneTwoOpenEllipse31 1) ≃ₜ ℝ :=
  cf31COneTwoOpenEllipseHomeomorph31 (by norm_num)

def cf31COneTwoTripleOpenEllipseChi31 :
    (cf31COneTwoOpenEllipse31 (2/3)) ≃ₜ ℝ :=
  cf31COneTwoOpenEllipseHomeomorph31 (by norm_num)

theorem cf31COneTwoGroundOpenEllipseChi_symmRead31 (χ : ℝ) :
    let y := (cf31COneTwoGroundOpenEllipseChi31.symm χ).val
    y = (-χ/cf31COneTwoOpenEllipseRadius31 1 χ,1/cf31COneTwoOpenEllipseRadius31 1 χ) ∧
      -y.1/y.2=χ := by
  intro y
  exact ⟨rfl, cf31COneTwoGroundOpenEllipseChi31.apply_symm_apply χ⟩

theorem cf31COneTwoTripleOpenEllipseChi_symmRead31 (χ : ℝ) :
    let y := (cf31COneTwoTripleOpenEllipseChi31.symm χ).val
    y = (-χ/cf31COneTwoOpenEllipseRadius31 (2/3) χ,1/cf31COneTwoOpenEllipseRadius31 (2/3) χ) ∧
      -y.1/y.2=χ := by
  intro y
  exact ⟨rfl, cf31COneTwoTripleOpenEllipseChi31.apply_symm_apply χ⟩

#print axioms cf31COneTwoGroundOpenEllipseChi_symmRead31
#print axioms cf31COneTwoTripleOpenEllipseChi_symmRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
