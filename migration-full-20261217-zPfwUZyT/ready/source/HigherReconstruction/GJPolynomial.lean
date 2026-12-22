import HigherReconstruction.GRFinal

/-!
# The coefficient of a product of noncommutative polynomials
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

theorem word_value (k : Type u) [Field k] (u w : List J) :
    word k u w = if w=u then 1 else 0 := by
  by_cases h : w=u
  · subst w;simp [word]
  · rw [if_neg h];exact Finsupp.single_eq_of_ne h

theorem delta_pair (k : Type u) [Field k] (u v w : List J) :
    sumCuts (fun l t => word k u l * word k v t) w = word k (u++v) w := by
  induction u generalizing w with
  | nil =>
    rw [sumCuts_only_first]
    · simp [word_value]
    · intro l r hl; simp [word_value,hl]
  | cons x u ih =>
    cases w with
    | nil => simp [sumCuts,word_value]
    | cons y w =>
      rw [sumCuts,word_value,if_neg (by simp),zero_mul,zero_add]
      by_cases h : y=x
      · subst y
        rw [sumCuts_congr (g:=fun l t => word k u l * word k v t) w,ih]
        · simp [word_value]
        · intro l t _;simp [word_value]
      · rw [sumCuts_congr (g:=fun _ _ => 0) w,sumCuts_zero]
        · simp [word_value,h]
        · intro l t _;simp [word_value,h]

theorem cat_value (P Q : Poly k J) (w : List J) :
    cat k J P Q w = sumCuts (fun l t => P l * Q t) w := by
  induction P using word_ind with
  | one u =>
    induction Q using word_ind with
    | one v => rw [cat_word,delta_pair]
    | zero => simp [sumCuts_zero]
    | add _ _ hf hg =>
      simp only [map_add,Finsupp.add_apply,hf,hg,mul_add,sumCuts_add]
    | smul a _ hf =>
      simp only [map_smul,Finsupp.smul_apply,hf,smul_eq_mul]
      rw [←sumCuts_mul_left]
      exact sumCuts_congr _ (fun _ _ _ => mul_left_comm _ _ _)
  | zero => simp [sumCuts_zero]
  | add _ _ hf hg =>
    simp only [map_add,LinearMap.add_apply,Finsupp.add_apply,hf,hg,add_mul,sumCuts_add]
  | smul a _ hf =>
    simp only [map_smul,LinearMap.smul_apply,Finsupp.smul_apply,hf,smul_eq_mul,mul_assoc,
      sumCuts_mul_left]

theorem sum_finite {X : Type*} (s : Finset X) (f : X → List J → List J → k)
    (w : List J) :
    ∑ i ∈ s, sumCuts (f i) w = sumCuts (fun l r => ∑ i ∈ s, f i l r) w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    simp only [sumCuts,Finset.sum_add_distrib]
    exact congrArg (_ + ·) (ih fun i l r => f i (a::l) r)

#print axioms delta_pair
#print axioms cat_value
#print axioms sum_finite
end HigherReconstruction.PCDual.GZ.Jacobi
