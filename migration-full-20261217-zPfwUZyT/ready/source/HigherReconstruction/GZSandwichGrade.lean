
import HigherReconstruction.GZSandwichApplication
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero wordDegree degree_append)
open scoped Classical BigOperators
universe u
variable {k I J L : Type u} [Field k] [Fintype L] {q : GradedQuiver I J}

omit [Fintype L] in
theorem prod_homogeneous {a b : ℤ} {x y : q.Path → k}
    (hx : homogeneous a x) (hy : homogeneous b y) :
    homogeneous (a+b) (prod x y) := by
  intro p h
  unfold prod CompletedPathProduct.mul
  rw [sumCuts_congr (g:=fun _ _ => 0) p.arrows, sumCuts_zero]
  intro l r e
  by_cases hl : q.Composable p.start l
  · by_cases hr : q.Composable (finish q p.start l) r
    · rw [full,dif_pos hl,full,dif_pos hr]
      by_cases z : degree I J q ⟨p.start,l,hl⟩ = a
      · rw [hy _ ?_,mul_zero]
        intro w
        apply h
        change -(wordDegree q l : ℤ) = a at z
        change -(wordDegree q r : ℤ) = b at w
        change -(wordDegree q p.arrows : ℤ) = a+b
        rw [← e,degree_append,Nat.cast_add]
        omega
      · rw [hx _ z,zero_mul]
    · rw [show full q y (finish q p.start l) r = 0 from dif_neg hr,mul_zero]
  · rw [show full q x p.start l = 0 from dif_neg hl,zero_mul]

omit [Fintype L] in
theorem pair_lc {S : Type u} (x : S → k) :
    RowFinite.pair x = Finsupp.linearCombination k x := by
  apply Finsupp.lhom_ext
  intro i a
  simp [RowFinite.pair_single,Finsupp.linearCombination_single,smul_eq_mul]

def sandwichDegree (r : L → ℤ) (c : Sandwich q L) : ℤ :=
  degree I J q c.1 + (r c.2.1 + degree I J q c.2.2)

theorem sandwich_row_degree (r : L → ℤ) (rel : L → q.Path → k)
    (g : ∀ i, homogeneous (r i) (rel i)) (p : q.Path) (c : Sandwich q L)
    (h : degree I J q p ≠ sandwichDegree r c) : sandwichRows rel p c = 0 := by
  rw [column_sandwich]
  have hsingle (z : q.Path) : homogeneous (degree I J q z) (Pi.single z (1:k)) := by
    rw [← atom_path]
    exact atom_grade z.start z.arrows
  have H := prod_homogeneous (hsingle c.1) (prod_homogeneous (g c.2.1) (hsingle c.2.2))
  exact H p h

#print axioms sandwich_row_degree
end HigherReconstruction.PCDual.GZ.Literal

