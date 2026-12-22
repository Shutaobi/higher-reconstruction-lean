import HigherReconstruction.GJRead

/-!
# Actual opposite generators give the exact cyclic derivatives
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

def delta (k : Type u) [Field k] (w : List (Tag J)) : PathArray k J :=
  monomial (graph J) k PUnit.unit w

theorem delta_apply (k : Type u) [Field k] (u : List (Tag J)) (p : Y J) :
    delta k u p = if p=path u then 1 else 0 :=
  congrFun (monomial_delta (graph J) k (path u)) p

variable [Fintype J] {W : Series k J} (G : Gamma (bouquet J) W)

theorem delta_grade (w : List (Tag J)) :
    delta k w ∈ G.gr.C (-(wtG w:ℤ)) := G.single_grade _ _

theorem word_zero (w : List (Tag J)) (h : wtG w = 0) : delta k w ∈ G.gr.C 0 := by
  have ht := delta_grade G w
  rw [h] at ht
  exact ht

theorem word_neg (w : List (Tag J)) (h : wtG w = 1) : delta k w ∈ G.gr.C (-1) := by
  have ht := delta_grade G w
  rw [h] at ht
  exact ht

theorem star_grade (a : J) :
    delta k [reverse a] ∈ G.gr.C (-1) := word_neg G _ rfl

theorem gradient_coeff (a : J) (w : List J) :
    coeff k J (G.gr.d (delta k [reverse a])) w = dCyc (order J) a W w.length w := by
  have he : G.gr.d (delta k [reverse a]) = gradient (bouquet J) W a := G.d_reverse a
  rw [he]
  exact gradient_letter (bouquet J) W a (orig w) rfl w rfl

theorem gradient_eq (a : J) :
    series k J (G.gr.d (delta k [reverse a])) = dCyc (order J) a W := by
  apply eq_of_read (series_valid _) (dCyc_graded a (graded (bouquet J) W G.normal))
  rw [read_series]
  exact funext (gradient_coeff G a)

theorem prepend (x : Tag J) (w : List (Tag J)) :
    G.ambient.mul (delta k [x]) (delta k w) = delta k (x::w) := by
  rw [G.product]
  have he : (graph J).dst x = PUnit.unit := Subsingleton.elim _ _
  have hx := monomial_cons (graph J) k PUnit.unit x w (bouquet_composable _ _)
  rw [he] at hx
  exact hx

#print axioms gradient_eq
#print axioms prepend
end HigherReconstruction.PCDual.GZ.Jacobi
