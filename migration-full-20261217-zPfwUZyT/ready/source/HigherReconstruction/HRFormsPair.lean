import HigherReconstruction.HRFormsBinary
import HigherReconstruction.HRFormsTower

/-! Compatible bracket operations, extended to interlaced homogeneous
tensor slots of the completed towers. The ingredient supplied by the
two Lie algebras is just the bracket at each cut and its reduction law. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight
open scoped TensorProduct
variable {k : Type} [Field k] {n l m : ℕ}
set_option maxHeartbeats 750000

structure Pair (k : Type) [Field k] where
  left : Tower k
  right : Tower k
  out : Tower k
  raw : ∀ m, left.G m →ₗ[k] right.G m →ₗ[k] out.G m
  lower : ∀ {i j} (h : i ≤ j) x y, out.down i j h (raw j x y) =
    raw i (left.down i j h x) (right.down i j h y)

namespace Pair
variable (B : Pair k) (q e f : ℤ)

theorem binary_drop {i j : ℕ} (h : i ≤ j)
    (x : B.left.G j ⊗[k] ↥(piece k n e)) (y : B.right.G j ⊗[k] ↥(piece k n f)) :
    (B.out.down i j h).rTensor (Forms k n) (binary n q e f (B.raw j) x y) =
      binary n q e f (B.raw i)
        ((B.left.down i j h).rTensor (piece k n e) x)
        ((B.right.down i j h).rTensor (piece k n f) y) := by
  induction x with
  | zero => simp
  | add _ _ a b => simp only [map_add,LinearMap.add_apply,a,b]
  | tmul v a =>
    induction y with
    | zero => simp
    | add _ _ c d => simp only [map_add,c,d]
    | tmul w b =>
      rw [binary_pure,map_smul,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul,B.lower,binary_pure]

def value (x : B.left.Limit (piece k n e)) (y : B.right.Limit (piece k n f)) :
    B.out.Limit (Forms k n) :=
  ⟨fun m => binary n q e f (B.raw m) (x.val m) (y.val m),by
    intro i j h
    rw [binary_drop,x.property i j h,y.property i j h]⟩

theorem value_at (x : B.left.Limit (piece k n e)) (y : B.right.Limit (piece k n f)) (m : ℕ) :
    (B.value q e f x y).val m = binary n q e f (B.raw m) (x.val m) (y.val m) := rfl

theorem value_pull (θ : Fin (l+1) → Fin (n+1))
    (x : B.left.Limit (piece k n e)) (y : B.right.Limit (piece k n f)) :
    changeForm B.out.G B.out.down (pull k θ).toLinearMap (B.value q e f x y) =
      B.value q e f
        (changeForm (U:=↥(piece k n e)) (V:=↥(piece k l e)) B.left.G B.left.down
          (pullPiece k θ e) x)
        (changeForm (U:=↥(piece k n f)) (V:=↥(piece k l f)) B.right.G B.right.down
          (pullPiece k θ f) y) :=
  Subtype.ext (funext fun m => binary_pull θ q e f (B.raw m) (x.val m) (y.val m))

theorem value_degree (x : B.left.Limit (piece k n e)) (y : B.right.Limit (piece k n f)) :
    ∃! z : B.out.Limit (piece k n (e+f)),
      changeForm B.out.G B.out.down (piece k n (e+f)).subtype z = B.value q e f x y := by
  apply Tower.in_piece
  intro m
  rw [value_at]
  generalize x.val m = v
  generalize y.val m = w
  induction v with
  | zero => simp
  | add _ _ a b =>
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ a b
  | tmul v a =>
    induction w with
    | zero => simp
    | add _ _ c d =>
      rw [map_add]
      exact Submodule.add_mem _ c d
    | tmul w b =>
      rw [binary_pure]
      apply Submodule.smul_mem
      exact ⟨B.raw m v w ⊗ₜ[k]
        (⟨a.val*b.val,Hom.times a.property b.property⟩ : piece k n (e+f)), rfl⟩

theorem value_d (p : ℤ) (x : B.left.Limit (piece k n e)) (y : B.right.Limit (piece k n f)) :
    χ k (p+q+1) • changeForm B.out.G B.out.down (d k n) (B.value q e f x y) =
      χ k 1 • B.value q (e+1) f
        (changeForm (U:=↥(piece k n e)) (V:=↥(piece k n (e+1))) B.left.G B.left.down
          (χ k p • diffPiece k n e) x) y +
      χ k (1+(p+e)) • B.value q e (f+1) x
        (changeForm (U:=↥(piece k n f)) (V:=↥(piece k n (f+1))) B.right.G B.right.down
          (χ k q • diffPiece k n f) y) := by
  have eq : ∀ z w : B.out.Limit (Forms k n),
      (∀ m, project B.out.G B.out.down m z = project B.out.G B.out.down m w) →
        z = w := fun _ _ h => Subtype.ext (funext h)
  apply eq
  intro m
  have at_m := binary_d p q e f (B.raw m) (x.val m) (y.val m)
  simp only [map_add,map_smul]
  simp only [inputD,← LinearMap.lTensor_smul] at at_m
  exact at_m

#print axioms binary_drop
#print axioms value_pull
#print axioms value_degree
#print axioms value_d
end Pair
end HigherReconstruction.HRForms
end
