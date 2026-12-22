import HigherReconstruction.PeifferWindowAdjoin

/-! Evaluation of the original free-h words in an actual end dg algebra.
Only the ordinary coefficient map and the image of the one supported
homotopy are required. The end dg algebra needs no extra global parity map.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined

open HHPrimitive.COS HHBarMap.DGSide
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) (D : AlgebraDG k) (a : Λ →ₐ[k] D.T) (h : D.T)
  (eh : a W.e * h = h) (he : h * a W.e = h)

private theorem boothFullEval_mul_aux31 {i : ℤ} {x y : W.Q}
    (xg : x ∈ (full W).W i) (ag : W.eval a h eh he x ∈ D.W i)
    (dx : D.d (W.eval a h eh he x) = W.eval a h eh he ((full W).d x))
    (dy : D.d (W.eval a h eh he y) = W.eval a h eh he ((full W).d y)) :
    D.d (W.eval a h eh he (x*y)) = W.eval a h eh he ((full W).d (x*y)) := by
  rw [map_mul,D.valid.leibniz ag,dx,dy,(full W).valid.leibniz xg,
    map_add,map_mul,map_smul,map_mul]

variable (a0 : ∀ x, a x ∈ D.W 0) (ad : ∀ x, D.d (a x) = 0)
  (h1 : h ∈ D.W (-1)) (hd : D.d h = a W.e)

include a0 ad h1 hd in
theorem boothFullEval_word_d31 {n : ℕ} (w : HAdjoin.Word Λ n) :
    D.d (W.eval a h eh he (W.word w)) =
      W.eval a h eh he ((full W).d (W.word w)) := by
  have c0 (x : Λ) : W.i x ∈ (full W).W 0 := by
    change W.i x ∈ W.signedPiece 0
    rw [W.signed_nonpos (show (0:ℤ) ≤ 0 from le_rfl)]
    exact W.i_mem x
  have ch : W.hc ∈ (full W).W (-1) := by
    change W.hc ∈ W.signedPiece (-1)
    rw [W.signed_nonpos (by decide : (-1:ℤ) ≤ 0)]
    exact W.h_mem
  have ac (x : Λ) : W.eval a h eh he (W.i x) ∈ D.W 0 := by
    rw [W.eval_i]
    exact a0 x
  have ah : W.eval a h eh he W.hc ∈ D.W (-1) := by
    rw [W.eval_hc]
    exact h1
  have dc (x : Λ) : D.d (W.eval a h eh he (W.i x)) =
      W.eval a h eh he ((full W).d (W.i x)) := by
    change D.d (W.eval a h eh he (W.i x)) = W.eval a h eh he (W.d (W.i x))
    rw [W.eval_i,W.d_i,map_zero]
    exact ad x
  have dh : D.d (W.eval a h eh he W.hc) =
      W.eval a h eh he ((full W).d W.hc) := by
    change D.d (W.eval a h eh he W.hc) = W.eval a h eh he (W.d W.hc)
    rw [W.eval_hc,W.d_h,W.eval_i]
    exact hd
  induction w with
  | atom x => exact dc x
  | more x w ih =>
    change D.d (W.eval a h eh he (W.i x * W.hc * W.word w)) =
      W.eval a h eh he ((full W).d (W.i x * W.hc * W.word w))
    have g : W.eval a h eh he (W.i x * W.hc) ∈ D.W (0+(-1)) := by
      rw [map_mul]
      exact D.valid.product (ac x) ah
    exact boothFullEval_mul_aux31 W D a h eh he
      ((full W).valid.product (c0 x) ch) g
      (boothFullEval_mul_aux31 W D a h eh he (c0 x) (ac x) (dc x) dh) ih

#print axioms boothFullEval_word_d31
end HigherReconstruction.PeifferBar.Adjoined
