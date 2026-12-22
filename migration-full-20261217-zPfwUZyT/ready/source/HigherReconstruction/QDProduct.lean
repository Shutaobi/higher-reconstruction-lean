import HigherReconstruction.QDProject

/-!
# Multiplication on projected coefficients

The target uses the ordinary completed path product (sum over all
two-piece cuts), independently of the ambient dg algebra's model.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Path
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (finish finish_append composable_append)
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first sumCuts_only_last wordDegree degree_append)
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X]
  {A : Discrete k V} {D : Pointed A}
  {I J : Type u} (q : GradedQuiver I J) (e : I)


open HigherReconstruction.PCTensor

def coeff (x : q.Miss e → k) (v : I) (s : List J) : k :=
  if h : q.Composable v s ∧ ¬Hit q e v s then x ⟨⟨v,s,h.1⟩,h.2⟩ else 0

def prod (x y : q.Miss e → k) (p : q.Miss e) : k :=
  CompletedPathProduct.mul q (coeff q e x) (coeff q e y) p.val.start p.val.arrows

theorem miss_cut (v : I) (s : List J) (h : ¬Hit q e v s)
    (l r : List J) (hl : l++r=s) :
    ¬Hit q e v l ∧ ¬Hit q e (finish q v l) r := by
  subst s
  constructor
  · rintro (hv | ⟨a,ha,hb⟩)
    · exact h (Or.inl hv)
    · exact h (Or.inr ⟨a,List.mem_append.mpr (Or.inl ha),hb⟩)
  · rintro (hv | ⟨a,ha,hb⟩)
    · exact no_end _ _ _ _ h _ _ rfl hv
    · exact h (Or.inr ⟨a,List.mem_append.mpr (Or.inr ha),hb⟩)

namespace Model
variable {q e} (M : Model q e D)

theorem coeff_select (x : Dual k V) (v : I) (s : List J) (h : ¬Hit q e v s) :
    coeff q e (M.select x) v s = x (M.t v s) := by
  by_cases hc : q.Composable v s
  · rw [coeff,dif_pos ⟨hc,h⟩,M.valid v s hc];rfl
  · rw [coeff,dif_neg (fun hp => hc hp.1),M.invalid v s hc,map_zero]

theorem mul_t (x y : Dual k V) (v : I) (s : List J) :
    D.mul x y (M.t v s) =
    sumCuts (fun l r => x (M.t v l) * y (M.t (finish q v l) r)) s := by
  change pairing x y (D.p.f (M.t v s)) = _
  rw [M.t_split,map_cuts]
  apply sumCuts_congr
  intro l r _
  rw [pairing_apply]

theorem select_mul (x y : Dual k V) :
    M.select (D.mul x y) = prod q e (M.select x) (M.select y) := by
  funext p
  rw [M.select_apply]
  have h := M.mul_t x y p.val.start p.val.arrows
  rw [M.valid _ _ p.val.valid] at h
  rw [h,prod,CompletedPathProduct.mul]
  apply sumCuts_congr
  intro l r hl
  obtain ⟨h₁,h₂⟩ := miss_cut q e p.val.start p.val.arrows p.property l r hl
  rw [M.coeff_select x _ _ h₁,M.coeff_select y _ _ h₂]

include M in
theorem prod_assoc (x y z : q.Miss e → k) :
    prod q e (prod q e x y) z = prod q e x (prod q e y z) := by
  have aux (u : q.Miss e → k) : ∃ f, M.select f = u := ⟨_,M.select_extend u⟩
  obtain ⟨f,rfl⟩ := aux x
  obtain ⟨g,rfl⟩ := aux y
  obtain ⟨h,rfl⟩ := aux z
  rw [←M.select_mul,←M.select_mul,←M.select_mul,←M.select_mul,D.assoc_mul]

theorem prod_zero (x y : D.corners.pieces.Total) :
    D.products.prod x y 0 = D.mul (x 0) (y 0) := by
  rw [Pieces.Products.prod,Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
  change Pieces.Products.put 0 (D.products.mul 0 0 (x 0) (y 0)) 0 = _
  rw [Pieces.Products.put_apply,D.products.dd_rule]
  exact D.prod_dd _ _

theorem project_mul (x y : D.corners.pieces.Total) :
    M.project.f (D.products.prod x y) = prod q e (M.project.f x) (M.project.f y) := by
  rw [M.project_apply,M.project_apply,M.project_apply,prod_zero,M.select_mul]

#print axioms prod_assoc
#print axioms project_mul
end Model
end HigherReconstruction.PCDual.Path
