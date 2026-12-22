import HigherReconstruction.HHBarCharGaps

/-!
# §2.4: iterated constant brackets on the full tensor coalgebra

With our suspended convention, [W,D] projects to minus the insertion
into D. Hence the brace transform is exp(-t ad_W). The result holds on
every word, not just at the evaluation on the empty word.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


variable (g : A → ℤ) (x : Letters k A) (p : ℤ) (D : Op k A)

def adPower : ℕ → Op k A
  | 0 => D
  | n+1 => comm 0 p (put g 0 x) (adPower n)

variable {g x p D}

theorem ad_form (hx : letter x ∈ Homogeneous k g 0) (h : Form g p D) (n : ℕ) :
    Form g p (adPower g x p D n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have f := (put_form g 0 x hx).comm ih
    rw [zero_add] at f
    exact f

theorem ad_project (hx : letter x ∈ Homogeneous k g 0) (h : Form g p D) (n : ℕ) (v : Words k A) :
    corestrict (adPower g x p D n v) =
      (-1:k)^n • corestrict (D ((⇑(put g 0 x))^[n] v)) := by
  induction n generalizing v with
  | zero => simp [adPower]
  | succ n ih =>
    rw [adPower,comm,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,map_sub,map_smul,put_read,(ad_form hx h n).counit_zero,zero_smul,
      zero_mul,sign_zero,one_smul,zero_sub,ih,Function.iterate_succ_apply,pow_succ',mul_smul,
      neg_one_smul]

theorem ad_all_gaps (hx : letter x ∈ Homogeneous k g 0) (h : Form g p D) (n : ℕ) (w : List A) :
    corestrict (adPower g x p D n (word w)) =
      ((-1:k)^n * n.factorial) • corestrict (D (gaps x n w)) := by
  rw [ad_project hx h,put_iterate,map_smul,map_smul,smul_smul]

theorem ad_empty (hx : letter x ∈ Homogeneous k g 0) (h : Form g p D) (n : ℕ) :
    corestrict (adPower g x p D n 1) =
      ((-1:k)^n * n.factorial) • corestrict (D ((letter x)^n)) := by
  simpa only [word_nil,gaps_empty] using ad_all_gaps hx h n []

theorem ad_divided [CharZero k] (hx : letter x ∈ Homogeneous k g 0) (h : Form g p D)
    (n : ℕ) (w : List A) :
    ((-1:k)^n / n.factorial) • corestrict (adPower g x p D n (word w)) =
      corestrict (D (gaps x n w)) := by
  have nz : (n.factorial:k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have e : (-1:k)^n / n.factorial * ((-1:k)^n * n.factorial) = 1 := by
    rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ nz,← mul_pow,
      neg_mul_neg,one_mul,one_pow]
  rw [ad_all_gaps hx h n w,smul_smul,e,one_smul]

#print axioms ad_project
#print axioms ad_all_gaps
#print axioms ad_empty
#print axioms ad_divided
end HigherReconstruction.Characteristic
