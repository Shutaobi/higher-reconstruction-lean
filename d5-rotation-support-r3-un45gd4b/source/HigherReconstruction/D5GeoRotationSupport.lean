import HigherReconstruction.D5GeoRotationCoeff

/-! The exact quadratic root convention characterizes the support of the
literal rotation on the D5 cover. Reflection is not used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.RotationSupport
open CovariantChart
open RotationCoeff (rotation_coeff)
open MvPowerSeries (coeff)
universe u
variable {K : Type u} [Field K]

private theorem cubic_sixth (a : K) (h : a^2-a+1=0) : a^3 = -1 ∧ a^6 = 1 := by
  have h₃ : a^3 = -1 := by linear_combination (a+1)*h
  refine ⟨h₃,?_⟩
  change a^(3*2)=1
  rw [pow_mul,h₃]
  norm_num

private theorem root_ne_zero (a : K) (h : a^2-a+1=0) : a≠0 := by
  intro ha
  rw [ha] at h
  norm_num at h

variable [CharZero K]

private theorem low_power (a : K) (h : a^2-a+1=0) (m : ℕ) (pos : 0<m) (lt : m<6) :
    a^m ≠ 1 := by
  obtain ⟨h₃,h₆⟩ := cubic_sixth a h
  have h₁' : a≠1 := by intro e; rw [e] at h; norm_num at h
  have hnegOne : a≠-1 := by intro e; rw [e] at h; norm_num at h
  have h₂ : a^2≠1 := by
    intro e
    have e' : (a-1)*(a+1)=0 := by linear_combination e
    rcases mul_eq_zero.mp e' with z | z
    · apply h₁'
      linear_combination z
    · apply hnegOne
      linear_combination z
  have h₄ : a^4≠1 := by
    intro e
    have hread : a^6 = a^2 := by
      calc
        _ = a^4 * a^2 := pow_add a 4 2
        _ = _ := by rw [e,one_mul]
    exact h₂ (hread.symm.trans h₆)
  have h₅ : a^5≠1 := by
    intro e
    have hread : a^6 = a := by
      calc
        _ = a^5 * a := pow_succ a 5
        _ = _ := by rw [e,one_mul]
    exact h₁' (hread.symm.trans h₆)
  have cases : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
  rcases cases with (rfl|rfl|rfl|rfl|rfl)
  · simpa only [pow_one] using h₁'
  · exact h₂
  · rw [h₃]; norm_num
  · exact h₄
  · exact h₅

/-- The quadratic equation forces exact order six; the five positive
smaller powers are excluded without a primitive-root library input. -/
theorem primitive_six (a : K) (h : a^2-a+1=0) :
    a^6=1 ∧ ∀ m : ℕ, 0<m → m<6 → a^m ≠ 1 :=
  ⟨(cubic_sixth a h).2,low_power a h⟩

omit [CharZero K] in
private theorem pow_reduce (a : K) (h : a^2-a+1=0) (m : ℕ) :
    a^m = a^(m%6) := by
  have h₆ := (cubic_sixth a h).2
  calc
    a^m = a^(m%6+6*(m/6)) := congrArg (fun n => a^n) (Nat.mod_add_div m 6).symm
    _ = _ := by rw [pow_add,pow_mul,h₆,one_pow,mul_one]

private theorem pow_separate (a : K) (h : a^2-a+1=0) {i j : ℕ}
    (ij : i<j) (j₆ : j<6) : a^i ≠ a^j := by
  intro e
  have d : i+(j-i)=j := by omega
  have e' : a^i*a^(j-i)=a^i*1 := by rw [←pow_add,d,mul_one,e]
  have h₀ : a^(j-i)=1 := mul_left_cancel₀ (pow_ne_zero _ (root_ne_zero a h)) e'
  exact low_power a h (j-i) (by omega) (by omega) h₀

/-- The manuscript's scalar convention gives exactly the sixth-order filter,
not merely the cube relation used to show the three coordinates are fixed. -/
theorem eigen_one_iff (a b : K) (ab : a*b=1) (h : a^2-a+1=0) (m n : ℕ) :
    a^m*b^n=1 ↔ m%6=n%6 := by
  have pab : a^n*b^n=1 := by rw [←mul_pow,ab,one_pow]
  have pba : b^n*a^n=1 := by rw [mul_comm,pab]
  constructor
  · intro e
    have hp := congrArg (fun x => x*a^n) e
    change (a^m*b^n)*a^n=1*a^n at hp
    rw [mul_assoc,pba,mul_one,one_mul,pow_reduce a h m,pow_reduce a h n] at hp
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact pow_separate a h hlt (Nat.mod_lt _ (by decide)) hp
    · exact pow_separate a h hlt (Nat.mod_lt _ (by decide)) hp.symm
  · intro hd
    have hp : a^m=a^n := by rw [pow_reduce a h m,pow_reduce a h n,hd]
    rw [hp,pab]

/-- The actual rotation-fixed series have precisely the congruent support.
This also restricts any finite polynomial viewed in the same cover. -/
theorem fixed_support (a b : K) (ab : a*b=1) (h : a^2-a+1=0) (f : CoverSeries K) :
    rotation a b f=f ↔ ∀ d : Bool →₀ ℕ, MvPowerSeries.coeff d f ≠ 0 → d false%6=d true%6 := by
  constructor
  · intro hf d hd
    have v := rotation_coeff a b f d
    rw [hf] at v
    apply (eigen_one_iff a b ab h (d false) (d true)).mp
    apply mul_left_cancel₀ hd
    rw [mul_one,←v]
  · intro support
    apply MvPowerSeries.ext
    intro d
    rw [rotation_coeff]
    by_cases hd : MvPowerSeries.coeff d f=0
    · rw [hd,zero_mul]
    · rw [(eigen_one_iff a b ab h (d false) (d true)).mpr (support d hd),mul_one]

/-- Use the pinned second scalar, namely the inverse of the first. -/
theorem fixed_support_of_inverse (a b : K) (h : a^2-a+1=0) (hb : b=a⁻¹)
    (f : CoverSeries K) :
    rotation a b f=f ↔ ∀ d : Bool →₀ ℕ, MvPowerSeries.coeff d f ≠ 0 → d false%6=d true%6 := by
  subst b
  exact fixed_support a a⁻¹ (mul_inv_cancel₀ (root_ne_zero a h)) h f

#print axioms primitive_six
#print axioms eigen_one_iff
#print axioms fixed_support_of_inverse

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.RotationSupport
end
