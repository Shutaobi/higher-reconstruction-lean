import HigherReconstruction.HRFormsCurv
import HigherReconstruction.HRFormsAxis

/-! For any of the completed operations, an Ω₀ simplex is determined
by its exterior degree zero component. The literal curvature really has
only its scalar residual equation; the vertical term and all positive
exterior rows vanish. -/
noncomputable section
namespace HigherReconstruction.HRForms
open scoped TensorProduct
variable {k : Type} [Field k] {e f : ℤ} {n : ℕ}
set_option maxHeartbeats 620000

theorem Pair.value_zero_left (B : Pair k) (q : ℤ)
    (y : B.right.Limit (piece k n f)) : B.value q e f 0 y = 0 := by
  apply Subtype.ext
  funext m
  rw [Pair.value_at]
  change HRForms.binary n q e f (B.raw m) 0 (y.val m) = 0
  rw [map_zero,LinearMap.zero_apply]

theorem Pair.value_zero_right (B : Pair k) (q : ℤ)
    (x : B.left.Limit (piece k n e)) : B.value q e f x 0 = 0 := by
  apply Subtype.ext
  funext m
  rw [Pair.value_at]
  exact map_zero _

theorem Chain.point_vertical (C : Chain k) (p : ℤ) (x : (C.G p).Limit (Forms k 0)) :
    C.verticalPart p 0 x = 0 := by
  have h : d k 0 = 0 := LinearMap.ext point_d
  have hz : changeForm (C.G p).G (C.G p).down (d k 0) x = 0 := by
    apply Subtype.ext; funext m
    change _ = 0
    rw [changeForm_at,h,LinearMap.lTensor_zero,LinearMap.zero_apply]
  rw [verticalPart,LinearMap.smul_apply,hz,smul_zero]

namespace Ops
variable (A : Ops k)

theorem positive_at_point (x : A.Zero 0) (a : ℕ) (ha : 0<a) : x a = 0 :=
  (A.D (-(a:ℤ)+1)).zeroOther (a:ℤ) (by omega) (x a)

theorem terms_at_point (x : A.Zero 0) (f : ℕ) (hf : 0<f) (i : Fin (f+1)) :
    A.term x f i = 0 := by
  unfold term
  by_cases hi : 0 < i.val
  · rw [positive_at_point A x i.val hi,Pair.value_zero_left,map_zero]
  · rw [positive_at_point A x (f-i.val) (by omega),Pair.value_zero_right,map_zero]

theorem curv_at_point (x : A.Zero 0) (f : ℕ) (hf : 0<f) : A.curv x f = 0 := by
  have h₁ : A.horizontal x f = 0 := by
    rw [horizontal,read,positive_at_point A x f hf,map_zero,map_zero]
  have h₂ : A.vertical x f = 0 := by
    cases f with
    | zero => rfl
    | succ a => rw [vertical,Chain.point_vertical,map_zero]
  rw [curv,h₁,h₂,Finset.sum_eq_zero (fun i _ => terms_at_point A x f hf i),smul_zero,zero_add,zero_add]

theorem point_iff (x : A.Zero 0) :
    A.MC x ↔ A.horizontal x 0 + (2:k)⁻¹ • A.term x 0 0 = 0 := by
  have h : A.curv x 0 = A.horizontal x 0 + (2:k)⁻¹ • A.term x 0 0 := by
    have ht : (∑ i : Fin (0+1), A.term x 0 i) = A.term x 0 0 := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
      intro j _ hj
      exact False.elim (hj (Fin.ext (show j.val = 0 from Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ j.isLt))))
    rw [curv,vertical,add_zero,ht]
  refine ⟨fun hx => h.symm.trans (hx 0),?_⟩
  intro h0 f
  cases f with
  | zero => exact h.trans h0
  | succ a => exact A.curv_at_point x _ (Nat.succ_pos a)

def pointEquiv : A.Zero 0 ≃ (A.D 1).Limit (piece k 0 0) where
  toFun x := x 0
  invFun y := fun
    | 0 => y
    | _+1 => 0
  left_inv x := by
    funext a
    cases a with
    | zero => rfl
    | succ j => exact (A.positive_at_point x _ (Nat.succ_pos j)).symm
  right_inv _ := rfl

#print axioms terms_at_point
#print axioms point_iff
#print axioms pointEquiv
end Ops
end HigherReconstruction.HRForms
end
