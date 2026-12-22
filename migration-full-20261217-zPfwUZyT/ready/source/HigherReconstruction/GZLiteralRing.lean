import HigherReconstruction.GZLiteralCuts
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (wordDegree sumCuts sumCuts_only_first sumCuts_only_last)
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem full_mul (x y : Dual k (Test k I J q)) :
    full q (chart.values (convolution x y)) =
    CompletedPathProduct.mul q (full q (chart.values x)) (full q (chart.values y)) := by
  funext v s
  by_cases h : q.Composable v s
  · rw [full,dif_pos h]
    exact product_eq x y ⟨v,s,h⟩
  · rw [full,dif_neg h]
    symm
    apply CompletedPathProduct.mul_valid q _ _ v s h
    all_goals intro w r hr; exact dif_neg hr

theorem assoc (x y z : Dual k (Test k I J q)) :
    convolution (convolution x y) z = convolution x (convolution y z) := by
  apply chart.values.injective
  funext p
  rw [product_eq,product_eq,full_mul,full_mul,CompletedPathProduct.mul_assoc]

def unit : Dual k (Test k I J q) :=
  chart.values.symm fun p => if p.arrows=[] then 1 else 0

def vertex (v : I) : Dual k (Test k I J q) :=
  chart.values.symm fun p => if p.start=v ∧ p.arrows=[] then 1 else 0

theorem full_unit (v : I) (s : List J) :
    full q (chart.values (unit (k:=k) (q:=q))) v s = if s=[] then 1 else 0 := by
  cases s with
  | nil => simp [unit,full,show q.Composable v [] from trivial]
  | cons a t => unfold full; split <;> simp [unit]

theorem full_vertex (e v : I) (s : List J) :
    full q (chart.values (vertex (k:=k) (q:=q) e)) v s = if v=e ∧ s=[] then 1 else 0 := by
  cases s with
  | nil => simp [vertex,full,show q.Composable v [] from trivial]
  | cons a t => unfold full; split <;> simp [vertex]

theorem unit_left (x : Dual k (Test k I J q)) : convolution unit x = x := by
  apply chart.values.injective
  funext p
  rw [product_eq,CompletedPathProduct.mul,sumCuts_only_first]
  · simp only [full_unit,if_true,one_mul,finish]
    rw [full,dif_pos p.valid]
  · intro l r h
    rw [full_unit,if_neg h,zero_mul]

theorem unit_right (x : Dual k (Test k I J q)) : convolution x unit = x := by
  apply chart.values.injective
  funext p
  rw [product_eq,CompletedPathProduct.mul,sumCuts_only_last]
  · simp only [full_unit,if_true,mul_one]
    rw [full,dif_pos p.valid]
  · intro l r h
    rw [full_unit,if_neg h,mul_zero]

theorem vertex_idem (e : I) : convolution (vertex (k:=k) (q:=q) e) (vertex e) = vertex e := by
  apply chart.values.injective
  funext p
  rw [product_eq,CompletedPathProduct.mul,sumCuts_only_first]
  · rw [full_vertex,full_vertex,vertex,LinearEquiv.apply_symm_apply]
    by_cases h : p.start=e <;> simp [h,finish]
  · intro l r h
    rw [full_vertex,if_neg (fun h' => h h'.2),zero_mul]

#print axioms assoc
#print axioms unit_left
#print axioms unit_right
#print axioms vertex_idem
end HigherReconstruction.PCDual.GZ.Literal

