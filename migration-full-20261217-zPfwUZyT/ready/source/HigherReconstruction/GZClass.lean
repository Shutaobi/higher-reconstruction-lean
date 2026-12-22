import HigherReconstruction.GZAlgebra

/-!
# Representative independence on the full completed cyclic quotient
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

def Same (U W : Series k J) : Prop := ∀ n, trace k J (U n) = trace k J (W n)

variable {W U : Series k J}

theorem Same.restrict (h : Same W U) : Same (cut q e W) (cut q e U) := by
  intro n
  rw [cut_class,cut_class,h n]

theorem Same.derivative (h : Same W U) (a : J) :
    dCyc (fun _ => 1) a W = dCyc (fun _ => 1) a U := by
  funext n
  exact congrArg (cyclicDeriv k a) (h (n+1))

theorem Same.gradient (h : Same W U) (a : J) :
    gradient q W a = gradient q U a := by
  funext p
  unfold GZ.gradient
  rw [h.derivative a]

variable {q e} [Fintype J]

def Target.transport (S : Target q e U) (h : Same W U) (hn : Normal q W)
    (hfix : cut q e W = W) : Target q e W where
  gr := S.gr
  ambient := S.ambient
  degree := S.degree
  one := S.one
  product := S.product
  equations := {
    normal := hn
    fixed := hfix
    continuous := S.equations.continuous
    derivation := S.equations.derivation
    d_vertex := S.equations.d_vertex
    d_original := S.equations.d_original
    d_reverse := by
      intro a ha
      rw [h.gradient q a]
      exact S.equations.d_reverse a ha
    d_time := S.equations.d_time }

set_option maxHeartbeats 1500000 in
theorem Target.invariant (T : Target q e W) (S : Target q e U) (h : Same W U) :
    T.dg = S.dg := by
  let Z := S.transport h T.equations.normal T.equations.fixed
  have he : T = Z := T.unique Z
  exact Eq.trans (congrArg Target.dg he) (show Z.dg = S.dg from rfl)

#print axioms Same.derivative
#print axioms Same.restrict
#print axioms Target.invariant
end HigherReconstruction.PCDual.GZ
