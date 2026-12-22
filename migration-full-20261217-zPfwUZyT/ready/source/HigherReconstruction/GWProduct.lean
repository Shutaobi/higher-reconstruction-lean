import HigherReconstruction.GWPresentation

/-!
# Weighted projections preserve the convolution filtration in length coordinates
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

open Finset

theorem read_piece (w : J → ℕ) (P : Series k J) (n : ℕ) (u : List J) :
    readList k J (piece w n P) u =
      if wt w u = n then readList k J P u else 0 := piece_eval _ _ _ _ _

theorem pick_product (w : J → ℕ) (l r : List J) (n : ℕ) (x y : k) :
    (∑ d ∈ antidiagonal n, (if wt w l=d.1 then x else 0) * (if wt w r=d.2 then y else 0)) =
      if wt w (l++r) = n then x*y else 0 := by
  rw [wt_append]
  by_cases h : wt w l + wt w r = n
  · rw [if_pos h,Finset.sum_eq_single_of_mem (wt w l,wt w r) (Finset.mem_antidiagonal.mpr h)]
    · simp
    · rintro ⟨a,b⟩ _ he
      by_cases ha : wt w l=a
      · have hb : wt w r ≠ b := fun hb => he (Prod.ext ha.symm hb.symm)
        simp [hb]
      · simp [ha]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    have he : a+b=n := Finset.mem_antidiagonal.mp hab
    by_cases ha : wt w l=a
    · have hb : wt w r ≠ b := fun hb => h (by rw [ha,hb,he])
      simp [hb]
    · simp [ha]

theorem piece_product (w : J → ℕ) {P Q : Series k J} (hp : Valid P) (hq : Valid Q) (n : ℕ) :
    piece w n (times P Q) =
    ∑ d ∈ antidiagonal n, times (piece w d.1 P) (piece w d.2 Q) := by
  have hv : Valid (∑ d ∈ antidiagonal n, times (piece w d.1 P) (piece w d.2 Q)) := by
    apply (valid k J).sum_mem
    exact fun d _ => Graded.times (piece_valid _ _ hp) (piece_valid _ _ hq)
  apply eq_of_read (piece_valid _ _ (hp.times hq)) hv
  funext u
  rw [read_piece,convolution_value hp hq,map_sum,Finset.sum_apply]
  simp only [convolution_value (piece_valid w _ hp) (piece_valid w _ hq),read_piece]
  rw [sum_finite]
  split
  · next he =>
    symm
    apply sumCuts_congr
    intro l r h
    rw [pick_product,h,if_pos he]
  · next he =>
    symm
    rw [sumCuts_congr (g:=fun _ _ => 0) u,sumCuts_zero]
    intro l r h
    rw [pick_product,h,if_neg he]

#print axioms piece_product
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
