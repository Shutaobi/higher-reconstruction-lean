import HigherReconstruction.DiagonalNormalSign
import HigherReconstruction.DiagonalNormalFree
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Pieces
variable (P : Pieces k A) {r : ℤ} {a u v : A}

def cut (p : ℤ) : Module.End k (A ⊗[k] A) :=
  (P.byDegree (fun q => if q ≤ p then 1 else 0)).rTensor A

theorem cut_tmul (p : ℤ) (ha : a ∈ P.G r) (b : A) :
    P.cut p (a ⊗ₜ[k] b) = if r ≤ p then a ⊗ₜ[k] b else 0 := by
  rw [cut,LinearMap.rTensor_tmul,P.weighted _ ha]
  split <;> simp

/-- Ordinary tensors have bounded left-degree support. -/
theorem cut_bound (z : A ⊗[k] A) : ∃ N : ℕ,
    ∀ p : ℤ, (p ≤ -(N:ℤ) → P.cut p z = 0) ∧ ((N:ℤ) ≤ p → P.cut p z = z) := by
  let B := fun x : A ⊗[k] A => ∃ N : ℕ,
    ∀ p : ℤ, (p ≤ -(N:ℤ) → P.cut p x = 0) ∧ ((N:ℤ) ≤ p → P.cut p x = x)
  have zero : B 0 := ⟨0,fun _ => ⟨fun _ => map_zero _,fun _ => map_zero _⟩⟩
  have add : ∀ x y, B x → B y → B (x+y) := by
    rintro x y ⟨n,h⟩ ⟨m,g⟩
    refine ⟨n+m,fun p => ?_⟩
    rw [map_add]
    exact ⟨fun t => by rw [(h p).1 (by omega),(g p).1 (by omega),add_zero],
      fun t => by rw [(h p).2 (by omega),(g p).2 (by omega)]⟩
  change B z
  induction z using TensorProduct.induction_on with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | tmul x y =>
    refine P.all (fun a => B (a ⊗ₜ[k] y)) x ?_ ?_ ?_
    · intro q a ha
      exact ⟨q.natAbs+1,fun p => by
        rw [P.cut_tmul p ha]
        exact ⟨fun _ => if_neg (by omega),fun _ => if_pos (by omega)⟩⟩
    · dsimp only;rw [TensorProduct.zero_tmul];exact zero
    · intro a b ha hb;rw [TensorProduct.add_tmul];exact add _ _ ha hb

def move (k : Type) [Field k] [Algebra k A] (u v : A) : Module.End k (A ⊗[k] A) :=
  TensorProduct.map ((LinearMap.mul k A).flip u) (LinearMap.mul k A v)

theorem move_tmul (x y : A) :
    move k u v (x ⊗ₜ[k] y) = (x*u) ⊗ₜ[k] (v*y) := rfl

theorem cut_move (hu : u ∈ P.G 2) (v : A) (p : ℤ) (z : A ⊗[k] A) :
    P.cut (p+2) (move k u v z) = move k u v (P.cut p z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    refine P.all (fun a => P.cut (p+2) (move k u v (a ⊗ₜ[k] y)) =
      move k u v (P.cut p (a ⊗ₜ[k] y))) x ?_ ?_ ?_
    · intro q a ha
      rw [move_tmul,P.cut_tmul _ (P.times ha hu),P.cut_tmul _ ha]
      simp only [add_le_add_iff_right]
      split
      · rw [move_tmul]
      · rw [map_zero]
    · simp
    · intro a b ha hb
      rw [TensorProduct.add_tmul,map_add,map_add,ha,hb,map_add,map_add]

theorem move_fixed (hu : u ∈ P.G 2) (z : A ⊗[k] A) (fixed : move k u v z = z) : z = 0 := by
  obtain ⟨N,h⟩ := P.cut_bound z
  have step : ∀ m : ℕ, P.cut (-(N:ℤ)+2*m) z = 0 := by
    intro m
    induction m with
    | zero => exact (h _).1 (by simp)
    | succ m ih =>
      have e := P.cut_move hu v (-(N:ℤ)+2*m) z
      rw [fixed,ih,map_zero] at e
      rw [show -(N:ℤ)+2*((↑(m+1):ℤ)) = -(N:ℤ)+2*m+2 by omega]
      exact e
  exact ((h _).2 (show (N:ℤ) ≤ -(N:ℤ)+2*N by omega)).symm.trans (step N)

theorem period_inj (hu : u ∈ P.G 2) (inv : v*u=1) :
    Function.Injective (Small.coeff P.sign u 1) := by
  let T := P.sign.toLinearMap.rTensor A
  have invol : ∀ x, P.sign (P.sign x) = x := by
    intro x
    refine P.all (fun a => P.sign (P.sign a) = a) x ?_ ?_ ?_
    · intro q a ha
      rw [P.sign_at ha,map_smul,P.sign_at ha,smul_smul,← parity_add]
      rw [parity,(show Even (q+q) from ⟨q,rfl⟩).neg_one_zpow,one_smul]
    · simp
    · intro a b ha hb;rw [map_add,map_add,ha,hb]
  have twice : ∀ z : A ⊗[k] A, T (T z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [T,LinearMap.rTensor_tmul,AlgHom.toLinearMap_apply,invol]
    | add a b ha hb => rw [map_add,map_add,ha,hb]
  have eqn (z : A ⊗[k] A) :
      (LinearMap.mul k A v).lTensor A (Small.coeff P.sign u 1 z) =
        move k u v (T z) - T z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Small.coeff_apply,one_smul,map_sub,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul]
      change _ ⊗ₜ[k] (v*b) - _ ⊗ₜ[k] (v*(u*b)) = _
      rw [← mul_assoc v u,inv,one_mul]
      rfl
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add];abel
  intro x y he
  have h := eqn (x-y)
  rw [map_sub,he,sub_self,map_zero] at h
  have t := P.move_fixed hu _ (sub_eq_zero.mp h.symm)
  exact sub_eq_zero.mp ((twice _).symm.trans (by rw [t,map_zero]))

#print axioms cut_bound
#print axioms move_fixed
#print axioms period_inj
end Pieces
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
