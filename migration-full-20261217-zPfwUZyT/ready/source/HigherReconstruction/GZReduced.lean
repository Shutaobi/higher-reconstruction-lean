import HigherReconstruction.GZExt
import HigherReconstruction.GZSource

/-!
# The Ginzburg differential of the surviving potential, characterized uniquely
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

abbrev Paths := (gamma q).Miss e

/-- Equations for Γ on the surviving subquiver. Both the arrow set
and all paths in the actual product avoid e. The reduced potential
has zero coefficients off that alphabet. No ambient model is used. -/
structure Reduced (U : Series k J) (d : Module.End k (Paths q e → k)) : Prop where
  normal : Normal q U
  fixed : cut q e U = U
  continuous : Rows d
  derivation : Leibniz (gamma q) e d
  d_vertex : ∀ i : I, i ≠ e → d (atom (gamma q) e k i []) = 0
  d_original : ∀ a : J, survives q e a →
    d (atom (gamma q) e k (q.src a) [original a]) = 0
  d_reverse : ∀ a : J, survives q e a →
    d (atom (gamma q) e k (q.dst a) [reverse a]) = fun p => gradient q U a p.val
  d_time : ∀ i : I, i ≠ e →
    d (atom (gamma q) e k i [time i]) =
      fun p => bracket q k (Finset.univ.filter (survives q e)) i p.val

namespace Reduced
variable {q e} {U : Series k J} {d d' : Module.End k (Paths q e → k)}

theorem unique (F : Reduced q e U d) (G : Reduced q e U d') : d = d' := by
  apply derivation_ext (gamma q) e F.continuous G.continuous F.derivation G.derivation
  · exact fun i hi => (F.d_vertex i hi).trans (G.d_vertex i hi).symm
  · intro b hb
    rcases b with (a|a)|i
    · exact (F.d_original a hb).trans (G.d_original a hb).symm
    · have h := (survives_reverse q e a).mp hb
      exact (F.d_reverse a h).trans (G.d_reverse a h).symm
    · have h := (survives_time q e i).mp hb
      exact (F.d_time i h).trans (G.d_time i h).symm

theorem support (F : Reduced q e U d) (n : ℕ) (w : List J)
    (h : ¬Good (survives q e) w) : U n w = 0 := by
  have hx := congrArg (fun W : Series k J => W n w) F.fixed.symm
  exact hx.trans ((erase_value (survives q e) (U n) w).trans (if_neg h))

omit [Fintype J] in
theorem coeff (q : GradedQuiver I J) (e : I) (W : Series k J) (n : ℕ) (w : List J) :
    cut q e W n w = if Good (survives q e) w then W n w else 0 :=
  erase_value _ (W n) w

#print axioms unique
#print axioms support
end Reduced
end HigherReconstruction.PCDual.GZ
