import HigherReconstruction.GZChart
import HigherReconstruction.GZAlgebra

/-!
# The minimal Ginzburg input supplies a genuine deleted target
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

open Ordinary
variable [Fintype J]

/-- Data on the original quiver supplied by a minimal Ginzburg
presentation. The finite graph is ordinary, its Ginzburg alphabet
is fixed, and all inputs refer to the original model. The path-product
coordinate isomorphism includes only continuity of its coordinate
functionals, not a precomputed basis for the discrete dual. -/
structure Presentation (T : PC k) (W : Series k J) where
  chart : PathChart (gamma q) e T.data
  normal : Normal q W
  d_reverse : ∀ a p, chart.values
    (T.space.data.pc.d (chart.single (q.dst a) [reverse a])) p = gradient q W a p
  d_time : ∀ i p, chart.values
    (T.space.data.pc.d (chart.single i [time i])) p = bracket q k Finset.univ i p

namespace Presentation
variable {q e} {T : PC k} {W : Series k J} (P : Presentation q e T W)

theorem equations : Equations q e P.chart.model W where
  normal := P.normal
  d_reverse := by
    intro a p
    rw [←P.chart.single_eq,P.chart.eval,P.d_reverse]
  d_time := by
    intro i p
    rw [←P.chart.single_eq,P.chart.eval,P.d_time]

def target : Target q e (cut q e W) := P.equations.target

include P in
theorem target_exists : Nonempty (Target q e (cut q e W)) := ⟨P.target⟩

theorem deleted_eq (S : Target q e (cut q e W)) :
    (Surviving.deleted P.chart.model).dg = S.dg :=
  P.equations.isGinzburg S

theorem d_letter (a : J) :
    T.space.data.pc.d (P.chart.single (q.src a) [original a]) = 0 := by
  rw [P.chart.single_eq]
  exact generator_zero _ _ _ rfl

#print axioms equations
#print axioms target
#print axioms deleted_eq
#print axioms d_letter
end Presentation
end HigherReconstruction.PCDual.GZ
