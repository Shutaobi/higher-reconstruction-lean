
import HigherReconstruction.GZSandwichBoundaryQP
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open CompletedPathProduct (wordDegree)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J}

theorem one_reverse (w : List (Letter I J)) (h : wordDegree (gamma q) w = 1) :
    ∃ l a r, w = l ++ (reverse a :: r) ∧ wordDegree (gamma q) l = 0 ∧ wordDegree (gamma q) r = 0 := by
  induction w with
  | nil => simp [wordDegree] at h
  | cons a w ih =>
    rcases a with ((a|a)|i)
    · have h' : wordDegree (gamma q) w = 1 := by
        change 0 + wordDegree (gamma q) w = 1 at h
        omega
      obtain ⟨l,b,r,hw,hl,hr⟩ := ih h'
      refine ⟨original a::l,b,r,congrArg (original a :: ·) hw,?_,hr⟩
      change 0 + wordDegree (gamma q) l = 0
      omega
    · refine ⟨[],a,w,rfl,rfl,?_⟩
      change 1 + wordDegree (gamma q) w = 1 at h
      omega
    · change 2 + wordDegree (gamma q) w = 1 at h
      omega

/-- Any actual monomial in degree −1 has the gradient sandwich boundary in the
degree-zero Ginzburg component. Literal signed Leibniz already handles general
words, while the prefix/terminal degree-zero condition yields sign +1 here. -/
theorem degree_minus_one_gradient (W : Moser.Series k J)
    (E : CoefficientDifferential (k:=k) (gamma q))
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (p : (gamma q).Path) (h : wordDegree (gamma q) p.arrows = 1) :
    ∃ l a r, p.arrows = l ++ (reverse a :: r) ∧
      wordDegree (gamma q) l = 0 ∧ wordDegree (gamma q) r = 0 ∧
      E.d (atom p.start p.arrows) =
        prod (atom p.start l) (prod (gradient q W a) (atom (q.src a) r)) := by
  obtain ⟨l,a,r,e,hl,hr⟩ := one_reverse (q:=q) p.arrows h
  refine ⟨l,a,r,e,hl,hr,?_⟩
  have hc := p.valid
  rw [e] at hc ⊢
  exact path_gradient W E rev p.start l a r hc hl hr

#print axioms one_reverse
#print axioms degree_minus_one_gradient
end HigherReconstruction.PCDual.GZ.Literal

