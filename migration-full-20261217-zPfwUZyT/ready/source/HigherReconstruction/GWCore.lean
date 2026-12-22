import HigherReconstruction.GWProduct

/-!
# The largest weight-homogeneous part of an arbitrary closed ideal
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Weights
open Chain
variable {w : J → ℕ}

theorem piece_add (w : J → ℕ) (n : ℕ) (P Q : Series k J) :
    piece w n (P+Q) = piece w n P + piece w n Q := by
  funext m
  exact map_add (coeffScale w (fun d => if d=n then (1:k) else 0)) (P m) (Q m)

theorem piece_smul (w : J → ℕ) (n : ℕ) (r : k) (P : Series k J) :
    piece w n (r • P) = r • piece w n P := by
  funext m
  exact map_smul (coeffScale w (fun d => if d=n then (1:k) else 0)) r (P m)

def invariant (w : J → ℕ) (I : Submodule k (Series k J)) : Submodule k (Series k J) where
  carrier := {P | Valid P ∧ ∀ n, piece w n P ∈ I}
  zero_mem' := by
    refine ⟨(valid k J).zero_mem,?_⟩
    intro n
    have he : piece w n (0 : Series k J) = 0 := by funext m;simp [piece,scale]
    rw [he]
    exact I.zero_mem
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨(valid k J).add_mem hx hy,?_⟩
    intro n
    rw [piece_add]
    exact I.add_mem (hx' n) (hy' n)
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    refine ⟨(valid k J).smul_mem c hx,?_⟩
    intro n
    rw [piece_smul]
    exact I.smul_mem c (hx' n)

theorem invariant_closed (w : J → ℕ) {I : Submodule k (Series k J)}
    (hI : ClosedIdeal (order J) I) : ClosedIdeal (order J) (invariant w I) where
  graded _ h := h.1
  left := by
    rintro P Q hp ⟨hq,hq'⟩
    refine ⟨hp.times hq,?_⟩
    intro d
    rw [piece_product _ hp hq]
    exact I.sum_mem fun i _ => hI.left _ _ (piece_valid _ _ hp) (hq' i.2)
  right := by
    rintro P Q ⟨hp,hp'⟩ hq
    refine ⟨hp.times hq,?_⟩
    intro d
    rw [piece_product _ hp hq]
    exact I.sum_mem fun i _ => hI.right _ _ (hp' i.1) (piece_valid _ _ hq)
  closed := by
    intro P hp h
    refine ⟨hp,?_⟩
    intro d
    apply hI.closed _ (piece_valid _ _ hp)
    intro n
    obtain ⟨Q,hq,he⟩ := h n
    refine ⟨piece w d Q,hq.2 d,?_⟩
    intro u hu
    rw [piece_eval,piece_eval,he u hu]

#print axioms invariant_closed
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
