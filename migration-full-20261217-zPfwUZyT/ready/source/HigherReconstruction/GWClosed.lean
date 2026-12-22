import HigherReconstruction.GWScale

/-!
# A closed homogeneous ideal is stable under arbitrary diagonal functions of weight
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

/-- Equivalent to closure under taking a single weight component inside the original
length-indexed completion. It is not an assertion of homogeneity in word length. -/
def piece (w : J → ℕ) (m : ℕ) (P : Series k J) : Series k J :=
  scale w (fun d => if d=m then 1 else 0) P

def Homogeneous (w : J → ℕ) (I : Submodule k (Series k J)) : Prop :=
  ∀ P ∈ I, ∀ m, piece w m P ∈ I

theorem piece_eval (w : J → ℕ) (m : ℕ) (P : Series k J) (n : ℕ) (u : List J) :
    piece w m P n u = if wt w u = m then P n u else 0 := by
  rw [piece,scale,coeffScale_value]
  split <;> simp

variable [Fintype J]

theorem stable_scale (f : ℕ → k) {I : Submodule k (Series k J)}
    (hI : ClosedIdeal (order J) I) (h : Homogeneous w I)
    {P : Series k J} (hp : P ∈ I) : scale w f P ∈ I := by
  apply hI.closed _ (scaled_valid w f (hI.graded _ hp))
  intro n
  let N := Finset.univ.sup w * n + 1
  refine ⟨∑ d ∈ Finset.range N, f d • piece w d P,
      I.sum_mem fun d _ => I.smul_mem _ (h _ hp d),?_⟩
  intro u hu
  have hu' : wt w u < N := Nat.lt_succ_of_le
    ((wt_upper (w:=w) u).trans (Nat.mul_le_mul_left _ hu.le))
  rw [Finset.sum_apply,Finsupp.finset_sum_apply,
    Finset.sum_eq_single_of_mem (wt w u) (Finset.mem_range.mpr hu')]
  · rw [Pi.smul_apply,Finsupp.smul_apply,piece_eval,if_pos rfl,scale,coeffScale_value]
    rfl
  · intro d _ hd
    rw [Pi.smul_apply,Finsupp.smul_apply,piece_eval,if_neg (Ne.symm hd),smul_zero]

#print axioms stable_scale
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
