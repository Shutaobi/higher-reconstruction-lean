import HigherReconstruction.DiagonalGradedWords
import HigherReconstruction.DiagonalIntegerSign

/-! # Homogeneous degree zero is genuinely central in the exterior algebra -/
namespace HigherReconstruction.DiagonalWord
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators DiagonalWeights
variable {A : Type*} [CommRing A] {V : Type*} [AddCommGroup V] [Module (Periodic A) V]
  {U : ℤ → V → Prop} {n m : ℤ} {x y : Ext (Periodic A) V} {r s : ℕ}


theorem Term.swap (h : Term U r n x) (p : ∀ {m v}, U m v → m=1)
    (v : V) : ExteriorAlgebra.ι (Periodic A) v * x =
      twist n (x * ExteriorAlgebra.ι (Periodic A) v) := by
  induction h with
  | one => rw [mul_one,one_mul]; rfl
  | zero => rw [mul_zero,zero_mul]; unfold twist; split <;> simp
  | add _ _ i j =>
    rw [mul_add,add_mul,i,j]
    unfold twist
    split <;> simp [add_comm]
  | @smul r n m x c hc _ i =>
    by_cases e : 2*(m/2)=m
    · rw [mul_smul_comm,smul_mul_assoc,i]
      unfold twist
      rw [show (m+n)%2=n%2 by omega]
      split <;> simp
    · rw [hc.odd_zero e,zero_smul,mul_zero,zero_mul]
      unfold twist
      split <;> simp
  | @wedge r n m x u hu _ i =>
    rw [← mul_assoc,eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _),
      neg_mul,mul_assoc,i,mul_assoc,p hu,add_comm 1 n,twist_succ]
    unfold twist
    split <;> simp
  | more _ i => exact i

theorem Form.central (h : Form U 0 x) (p : ∀ {m v}, U m v → m=1)
    (z : Ext (Periodic A) V) : z*x = x*z := by
  obtain ⟨r,h⟩ := h
  induction z using CliffordAlgebra.left_induction with
  | algebraMap a => exact Algebra.commutes _ _
  | add _ _ i j => rw [add_mul,mul_add,i,j]
  | ι_mul z v i =>
    change ExteriorAlgebra.ι (Periodic A) v * z * x = x * (ExteriorAlgebra.ι (Periodic A) v * z)
    rw [mul_assoc,i,← mul_assoc,← mul_assoc]
    exact congrArg (fun t => t*z) (h.swap p v)

#print axioms Form.central
end
end HigherReconstruction.DiagonalWord
