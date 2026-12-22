
import HigherReconstruction.GZSandwichBoundaryWord
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open CompletedPathProduct (wordDegree)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem path_gradient (W : Moser.Series k J)
    (E : CoefficientDifferential (k:=k) (gamma q))
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (v : I) (l : List (Letter I J)) (a : J) (r : List (Letter I J))
    (h : (gamma q).Composable v (l ++ (reverse a :: r)))
    (hl : wordDegree (gamma q) l = 0) (hr : wordDegree (gamma q) r = 0) :
    E.d (atom v (l++(reverse a::r))) =
      prod (atom v l) (prod (gradient q W a) (atom (q.src a) r)) := by
  rw [boundary_word E v l (reverse a) r h hl hr]
  have eq : atom (k:=k) (q:=gamma q) (q.dst a) [reverse a] = single (q:=q) (q.dst a) [reverse a] := by
    funext p
    by_cases h : p.start = q.dst a ∧ p.arrows = [reverse a] <;> simp [atom,single,h]
  have hh : E.d (atom (k:=k) (q:=gamma q) (q.dst a) [reverse a]) = gradient q W a :=
    by rw [eq]; exact funext (rev a)
  exact congrArg (fun x => prod (atom v l) (prod x (atom (q.src a) r))) hh

#print axioms path_gradient
end HigherReconstruction.PCDual.GZ.Literal

