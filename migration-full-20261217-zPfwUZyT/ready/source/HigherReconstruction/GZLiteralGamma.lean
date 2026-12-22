
import HigherReconstruction.GZLiteralAmbient
import HigherReconstruction.GZLiteralUnique
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Ordinary Moser
open scoped Classical
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} [Fintype J]

omit [Fintype J] in
theorem monomial_atom (i : I) (s : List J) :
    monomial q k i s = atom (q:=q) i s := by
  funext p
  by_cases h : p.start=i ∧ p.arrows=s <;> simp [monomial,atom,h]

omit [Fintype J] in
theorem gamma_monomial_single (i : I) (s : List (Letter I J)) :
    monomial (gamma q) k i s = single (q:=q) i s := by
  funext p
  by_cases h : p.start=i ∧ p.arrows=s <;> simp [monomial,single,h]

def asGamma (E : CoefficientDifferential (k:=k) (gamma q)) (W : Series k J)
    (normal : Normal q W)
    (rev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (ti : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p) :
    Gamma q W where
  gr := coefficientGrading E
  ambient := coefficientAmbient E
  degree := fun _ _ => Iff.rfl
  one p := by
    change chart.values (unit (k:=k) (q:=gamma q)) p = _
    unfold unit
    rw [LinearEquiv.apply_symm_apply]
    by_cases h : p.arrows=[] <;> simp [h]
  product _ _ := rfl
  normal := normal
  continuous := coefficient_rows E
  d_vertex i := by
    change E.d (monomial (gamma q) k i []) = 0
    rw [monomial_atom]
    exact generator_zero E i [] rfl
  d_original a := by
    change E.d (monomial (gamma q) k (q.src a) [original a]) = 0
    rw [monomial_atom]
    exact generator_zero E (q.src a) [original a] rfl
  d_reverse a := by
    change E.d (monomial (gamma q) k (q.dst a) [reverse a]) = _
    rw [gamma_monomial_single]
    exact funext (rev a)
  d_time i := by
    change E.d (monomial (gamma q) k i [time i]) = _
    rw [gamma_monomial_single]
    exact funext (ti i)

#print axioms asGamma
end HigherReconstruction.PCDual.GZ.Literal

