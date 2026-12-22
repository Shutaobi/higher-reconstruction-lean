
import HigherReconstruction.GZSandwichProduct
import HigherReconstruction.GZLiteralUnique
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (wordDegree)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem prod_assoc (x y z : q.Path → k) : prod (prod x y) z = prod x (prod y z) := by
  funext p
  change CompletedPathProduct.mul q (full q (prod x y)) (full q z) p.start p.arrows =
    CompletedPathProduct.mul q (full q x) (full q (prod y z)) p.start p.arrows
  rw [show full q (prod x y) = CompletedPathProduct.mul q (full q x) (full q y) from
      funext fun v => funext fun s => full_prod x y v s,
      show full q (prod y z) = CompletedPathProduct.mul q (full q y) (full q z) from
      funext fun v => funext fun s => full_prod y z v s,
      CompletedPathProduct.mul_assoc]

theorem atom_append (v : I) (l r : List J) (h : q.Composable v (l++r)) :
    prod (atom (k:=k) v l) (atom (finish q v l) r) = atom (q:=q) v (l++r) := by
  induction l generalizing v with
  | nil =>
    funext p
    unfold prod CompletedPathProduct.mul
    rw [CompletedPathProduct.sumCuts_only_first]
    · simp only [finish,List.nil_append] 
      rw [atom_full _ _ (show q.Composable v [] from trivial),
        atom_full _ _ (show q.Composable v r from h)]
      by_cases hv : p.start=v <;> simp [hv,atom]
    · intro a b hn
      rw [atom_full _ _ (show q.Composable v [] from trivial)]
      simp [hn]
  | cons a l ih =>
    have hl := (composable_append q v (a::l) r).mp h
    rw [← atom_cons v a l hl.1,prod_assoc]
    change prod (atom v [a]) (prod (atom (q.dst a) l) (atom (finish q (q.dst a) l) r)) =
      atom v (a::(l++r))
    rw [ih _ h.2]
    exact atom_cons v a (l++r) h

theorem signed_zero {x : q.Path → k} (h : homogeneous 0 x) : signed x = x := by
  funext p
  by_cases H : degree I J q p = 0
  · simp [signed,H,Discrete.parity]
  · simp [signed,h p H]

theorem boundary_word (E : CoefficientDifferential (k:=k) q)
    (v : I) (l : List J) (a : J) (r : List J)
    (h : q.Composable v (l ++ (a::r)))
    (hl : wordDegree q l=0) (hr : wordDegree q r=0) :
    E.d (atom v (l++(a::r))) =
      prod (atom v l) (prod (E.d (atom (q.src a) [a])) (atom (q.dst a) r)) := by
  have H := (composable_append q v l (a::r)).mp h
  rw [← atom_append v l (a::r) h,← atom_cons _ _ _ H.2,E.leibniz,E.leibniz]
  have hz : homogeneous 0 (atom (k:=k) (q:=q) v l) := by
    have e := atom_grade (k:=k) (q:=q) v l
    simpa [hl] using e
  rw [generator_zero E v l hl,generator_zero E (q.dst a) r hr, signed_zero hz,← H.2.1]
  have z₁ (x : q.Path → k) : prod 0 x = 0 := by
    funext p
    unfold prod CompletedPathProduct.mul
    refine (CompletedPathProduct.sumCuts_congr p.arrows (g:=fun _ _ => 0) ?_).trans
      (CompletedPathProduct.sumCuts_zero p.arrows)
    intro b c _
    have h0 (v : I) (u : List J) : full q (0 : q.Path → k) v u = 0 := by unfold full; split <;> rfl
    rw [h0,zero_mul]
  have z₂ (x : q.Path → k) : prod x 0 = 0 := by
    funext p
    unfold prod CompletedPathProduct.mul
    refine (CompletedPathProduct.sumCuts_congr p.arrows (g:=fun _ _ => 0) ?_).trans
      (CompletedPathProduct.sumCuts_zero p.arrows)
    intro b c _
    have h0 (v : I) (u : List J) : full q (0 : q.Path → k) v u = 0 := by unfold full; split <;> rfl
    rw [h0,mul_zero]
  rw [z₁,z₂,add_zero,zero_add]

#print axioms atom_append
#print axioms boundary_word
end HigherReconstruction.PCDual.GZ.Literal

