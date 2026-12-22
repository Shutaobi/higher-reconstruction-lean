import HigherReconstruction.GJTheorem

/-!
# Vertex evaluations kill every boundary of a minimal completed Ginzburg model
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

def stationary (i : I) : (gamma q).Path := ⟨i,[],trivial⟩

theorem full_stationary (x : (gamma q).Path → k) (i : I) :
    full (gamma q) x i [] = x (stationary q i) := by
  rw [full,dif_pos (show (gamma q).Composable i [] from trivial)]
  rfl

theorem convolution_empty (x y : (gamma q).Path → k) (i : I) :
    convolution (gamma q) x y (stationary q i) = x (stationary q i) * y (stationary q i) := by
  change full (gamma q) x i [] * full (gamma q) y i [] = _
  rw [full_stationary,full_stationary]

theorem gradient_empty {W : Series k J} (h : Normal q W) (a : J) (i : I) :
    gradient q W a (stationary q i) = 0 := by
  by_cases he : i = q.dst a
  · rw [gradient_letter q W a _ he [] rfl]
    change deriv k a (W 1) [] = 0
    rw [minimal q h 1 (by decide),map_zero];rfl
  · exact if_neg he

theorem bracket_empty (k : Type u) [Field k] (s : Finset J) (i j : I) :
    bracket q k s i (stationary q j) = 0 := by
  by_cases he : j=i
  · rw [bracket_letters q s i _ he [] rfl]
    rw [moment,Finsupp.finset_sum_apply]
    apply Finset.sum_eq_zero
    intro a _
    unfold momentTerm
    split <;> split <;> simp [Jacobi.word_value]
  · exact if_neg he

open Ordinary Jacobi

namespace Gamma
variable {q} [Fintype J] {W : Series k J} (G : Gamma q W)

theorem d_single_empty (x : Letter I J) (j : I) :
    G.gr.d (monomial (gamma q) k ((gamma q).src x) [x]) (stationary q j) = 0 := by
  rcases x with (a|a)|i
  · exact congrFun (G.d_original a) _
  · exact (congrFun (G.d_reverse a) _).trans (gradient_empty q G.normal a j)
  · exact (congrFun (G.d_time i) _).trans (bracket_empty q k _ i j)

theorem d_word_empty (i : I) (s : List (Letter I J)) (hs : (gamma q).Composable i s) (j : I) :
    G.gr.d (monomial (gamma q) k i s) (stationary q j) = 0 := by
  cases s with
  | nil => exact congrFun (G.d_vertex i) _
  | cons x s =>
    have he : G.gr.d (monomial (gamma q) k i [x]) (stationary q j) = 0 :=
      hs.1 ▸ G.d_single_empty x j
    have hz : monomial (gamma q) k i [x] (stationary q j) = 0 :=
      if_neg (fun h => List.noConfusion h.2)
    rw [G.diff_product _ _ _ hs,Pi.add_apply,Pi.smul_apply,
      convolution_empty,convolution_empty,he,hz,zero_mul,zero_mul,smul_zero,zero_add]

theorem d_empty (x : (gamma q).Path → k) (i : I) :
    G.gr.d x (stationary q i) = 0 := by
  obtain ⟨s,hs⟩ := G.continuous (stationary q i)
  rw [hs x (∑ p ∈ s, x p • monomial (gamma q) k p.start p.arrows) (by
    intro p hp; simp [Finset.sum_apply,monomial_delta,hp])]
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [map_smul,Pi.smul_apply,G.d_word_empty _ _ p.valid,smul_zero]

#print axioms d_empty
#print axioms bracket_empty
end Gamma
end HigherReconstruction.PCDual.GZ
