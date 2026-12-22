import HigherReconstruction.HRFormsGrade

/-! Graded commutativity is proved on arbitrary homogeneous elements of
the barycentric quotient, not just on the displayed generator pairs. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight
variable {k : Type} [Field k] {n : ℕ} {a b : Forms k n} {p q : ℤ}
set_option maxHeartbeats 700000

private theorem commute_from_generators (z : Forms k n) (p : ℤ)
    (ht : ∀ i, z * x k i false = x k i false * z)
    (hd : ∀ i, z * x k i true = χ k p • (x k i true * z))
    (h : Hom q b) : z*b = χ k (p*q) • (b*z) := by
  induction h with
  | zero => simp
  | scalar c =>
    rw [mul_zero,show χ k 0 = 1 by simp [χ],one_smul]
    exact (Algebra.commutes c z).symm
  | time i => rw [mul_zero,show χ k 0 = 1 by simp [χ],one_smul,ht]
  | form i => rw [mul_one,hd]
  | plus _ _ ih₁ ih₂ => rw [mul_add,ih₁,ih₂,add_mul,smul_add]
  | @times q s u v _ _ ih₁ ih₂ =>
    rw [← mul_assoc,ih₁,smul_mul_assoc,mul_assoc u z v,ih₂,mul_smul_comm,
      ← mul_smul,← sign_sum,mul_add,← mul_assoc]

theorem Hom.comm (ha : Hom p a) (hb : Hom q b) :
    a*b = χ k (p*q) • (b*a) := by
  induction ha with
  | zero => simp
  | scalar c =>
    rw [zero_mul,show χ k 0 = 1 by simp [χ],one_smul]
    exact Algebra.commutes c b
  | time i =>
    exact commute_from_generators _ 0 (tt k i) (fun j => by
      rw [show χ k 0 = 1 by simp [χ],one_smul]; exact td k i j) hb
  | form i =>
    exact commute_from_generators _ 1 (fun j => (td k j i).symm) (fun j => by
      rw [show χ k 1 = -1 by simp [χ]]
      exact (dd k i j).trans (neg_one_smul k _).symm) hb
  | plus _ _ ih₁ ih₂ => rw [add_mul,ih₁,ih₂,mul_add,smul_add]
  | @times p r u v _ _ ih₁ ih₂ =>
    rw [mul_assoc,ih₂,mul_smul_comm,← mul_assoc u b v,ih₁,smul_mul_assoc,
      ← mul_smul,← sign_sum,add_mul,add_comm (r*q) (p*q),mul_assoc]

private theorem reject_nonunit {V : Type} [AddCommGroup V] [Module k V]
    (t : k) (ht : 1-t ≠ 0) (v : V) (e : v = t • v) : v=0 := by
  have he : ((1:k)-t) • v = 0 := by
    rw [sub_smul,one_smul,sub_eq_zero]
    exact e
  exact (smul_eq_zero.mp he).resolve_left ht

theorem Hom.odd_square [CharZero k] (ha : Hom p a) (hp : p%2=1) : a*a = 0 := by
  have e := ha.comm ha
  have h : χ k (p*p) = -1 := by
    rw [show χ k (p*p) = χ k 1 from sign_congr (by rw [Int.mul_emod,hp]; norm_num)]
    simp [χ]
  exact reject_nonunit (χ k (p*p)) (by rw [h]; norm_num) (a*a) e

#print axioms Hom.comm
#print axioms Hom.odd_square
end HigherReconstruction.HRForms
end
