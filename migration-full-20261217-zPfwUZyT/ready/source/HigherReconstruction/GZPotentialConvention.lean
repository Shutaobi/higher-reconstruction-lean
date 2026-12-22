import HigherReconstruction.GZPresentation

/-! For ordinary quivers, use the opposite potential (not a change in
the actual chosen comparison or in the vertex labels) to convert the
negative circular derivative convention. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg HigherReconstruction.Moser
open Ordinary
open scoped Classical
universe u
variable {k I J : Type u} [Field k]
  {q : GradedQuiver I J} {e : I}

theorem normal_neg {W : Series k J} (h : Normal q W) : Normal q (-W) := by
  intro n
  exact (cycles q k n).neg_mem (h n)

theorem gradient_neg (W : Series k J) (a : J) (p : (gamma q).Path) :
    gradient q (-W) a p = -gradient q W a p := by
  by_cases hp : p.start = q.dst a
  · simp only [gradient,if_pos hp]
    by_cases h : ∃ w : List J, w.map (original (I:=I)) = p.arrows
    · simp only [read,dif_pos h,dCyc,Pi.neg_apply,map_neg,Finsupp.neg_apply]
    · simp only [read,dif_neg h,neg_zero]
  · simp only [gradient,if_neg hp,neg_zero]

variable [Fintype J] {T : PC k} {W : Series k J}
def negativeDerivativePresentation (chart : PathChart (gamma q) e T.data)
    (normal : Normal q W)
    (reverse_neg : ∀ a p, chart.values
        (T.space.data.pc.d (chart.single (q.dst a) [reverse a])) p = -gradient q W a p)
    (time_same : ∀ i p, chart.values
        (T.space.data.pc.d (chart.single i [time i])) p = bracket q k Finset.univ i p) :
    Presentation q e T (-W) where
  chart := chart
  normal := normal_neg normal
  d_reverse := fun a p => (reverse_neg a p).trans (gradient_neg W a p).symm
  d_time := time_same

#print axioms gradient_neg
#print axioms negativeDerivativePresentation
end HigherReconstruction.PCDual.GZ
