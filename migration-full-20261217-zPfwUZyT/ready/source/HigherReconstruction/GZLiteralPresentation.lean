import HigherReconstruction.GZLiteralDifferential
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open scoped Classical TensorProduct
universe u
variable {k I J : Type u} [Field k] {q : GradedQuiver I J} [Fintype J] (e : I)

def single (v : I) (w : List (Letter I J)) : (gamma q).Path → k :=
  fun p => if p.start=v ∧ p.arrows=w then 1 else 0

/-- The cited completed Ginzburg differential is specified on the actual
path functions. No extra data identify those functions with a PC model. -/
def presentation (E : CoefficientDifferential (k:=k) (gamma q)) (W : Series k J)
    (normal : Normal q W)
    (reverse_eq : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (time_eq : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p) :
    Presentation q e (E.differential.pc e) W where
  chart := E.differential.pathChart e
  normal := normal
  d_reverse := by
    intro a p
    rw [E.read_d]
    change E.d (chart.values (chart.values.symm _)) p = _
    rw [LinearEquiv.apply_symm_apply]
    convert reverse_eq a p using 3
    rename_i z
    by_cases H : z.start = q.dst a ∧ z.arrows = [reverse a] <;> simp [single,H]
  d_time := by
    intro i p
    rw [E.read_d]
    change E.d (chart.values (chart.values.symm _)) p = _
    rw [LinearEquiv.apply_symm_apply]
    convert time_eq i p using 3
    rename_i z
    by_cases H : z.start = i ∧ z.arrows = [time i] <;> simp [single,H]

#print axioms presentation
end HigherReconstruction.PCDual.GZ.Literal

