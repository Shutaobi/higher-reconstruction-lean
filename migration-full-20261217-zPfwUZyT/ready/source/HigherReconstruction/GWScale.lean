import HigherReconstruction.GCRecognize

/-!
# Simultaneous length and weight coordinates without a change of completion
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

/-- Multiply every length-graded coefficient at a word u by f(wt w u). -/
def coeffScale (w : J → ℕ) (f : ℕ → k) : Poly k J →ₗ[k] Poly k J :=
  Finsupp.linearCombination k (fun u => f (wt w u) • word k u)

theorem coeffScale_word (w : J → ℕ) (f : ℕ → k) (u : List J) :
    coeffScale w f (word k u) = f (wt w u) • word k u := by
  simp [coeffScale,word]

theorem coeffScale_value (w : J → ℕ) (f : ℕ → k) (p : Poly k J) (u : List J) :
    coeffScale w f p u = f (wt w u) * p u := by
  induction p using word_ind with
  | one v =>
    rw [coeffScale_word,Finsupp.smul_apply,smul_eq_mul]
    by_cases h : u=v
    · rw [h]
    · simp [word_value,h]
  | zero => simp
  | add a b ha hb => rw [map_add,Finsupp.add_apply,Finsupp.add_apply,ha,hb,mul_add]
  | smul r a ha => rw [map_smul,Finsupp.smul_apply,Finsupp.smul_apply,ha,smul_eq_mul,
      smul_eq_mul,mul_left_comm]

theorem coeffScale_homogeneous (f : ℕ → k) {p : Poly k J} {d : ℕ}
    (hp : p ∈ homogeneous k w d) : coeffScale w f p = f d • p := by
  apply Finsupp.ext
  intro u
  rw [coeffScale_value,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : wt w u = d
  · rw [h]
  · rw [homogeneous_support hp h,mul_zero,mul_zero]

theorem coeffScale_commutes (w : J → ℕ) (f : ℕ → k) (a : J) (p : Poly k J) :
    deriv k a (coeffScale w f p) =
    coeffScale w (fun n => f (n+w a)) (deriv k a p) := by
  induction p using word_ind with
  | one u =>
    have ht := deriv_weight w a (word_mem w u rfl : word k u ∈ _)
    rw [coeffScale_word,map_smul,coeffScale_homogeneous _ ht.1]
    by_cases h : wt w u < w a
    · rw [ht.2 h,smul_zero,smul_zero]
    · rw [Nat.sub_add_cancel (Nat.le_of_not_gt h)]
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul r x hx => simp only [map_smul,hx]

def scale (w : J → ℕ) (f : ℕ → k) (P : Series k J) : Series k J :=
  fun n => coeffScale w f (P n)

theorem scaled_valid (w : J → ℕ) (f : ℕ → k) {P : Series k J} (hp : Valid P) :
    Valid (scale w f P) := by
  intro n
  have hm := hp n
  change coeffScale w f (P n) ∈ homogeneous k (order J) n
  generalize P n = p at hm ⊢
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,hu,rfl⟩ := hx
    rw [coeffScale_word]
    exact Submodule.smul_mem _ _ (word_mem _ _ hu)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add];exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul];exact Submodule.smul_mem _ _ hx

#print axioms coeffScale_commutes
#print axioms scaled_valid
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
