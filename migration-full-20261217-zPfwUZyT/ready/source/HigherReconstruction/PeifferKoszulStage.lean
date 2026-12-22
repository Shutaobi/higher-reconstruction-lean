import HigherReconstruction.PeifferKoszulDelta
import HigherReconstruction.PeifferNodeRecognition

/-! # Actual simple Ext multiplicities in the reconstruction hypotheses
The source has no root, CY, Matlis, dimension, finiteness or AR input.
BCL is still explicitly the comparison on finite-dimensional modules. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap COS Periodic ResidueDual Node
universe u
variable {k Λ S : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0] [Nontrivial Λ]

structure Comparisons where
  transfer : NCCR.Transfer (presentation W)
  bcl : NCCR.Restriction (presentation W) W.words.fragment.q
  L : AlgebraDG k
  booth : Booth (full W) L
  period : PeriodUnit L (-2)

variable {W} [CommRing S] [Algebra k S] {r : Reflection k S}
  (Y : Auslander W.words r) [NeZero (2:k)]
  (P : r.Axes) (stable : r.σ r.axisVar = r.axisVar)
  (hS : FiniteQuotient.ThirdProjective S)
  (a : Comparisons W)

open HHPrimitive.Rebase
set_option maxHeartbeats 1300000

include hS Y a in
theorem above_axis : Intrinsic.Above (presentation W) 3 := by
  intro X V _ _ _ _ _ _ _ _ _ _ i hi
  let θ := AxisSimple.right Y.series
  haveI : FiniteDimensional k X := Module.Finite.of_surjective
    (AxisSimple.line θ X).toLinearMap (AxisSimple.line θ X).surjective
  haveI : FiniteDimensional k V := Module.Finite.of_surjective
    (AxisSimple.line θ V).toLinearMap (AxisSimple.line θ V).surjective
  letI := NCCR.res W.words.fragment.q X
  letI := NCCR.res W.words.fragment.q V
  letI := NCCR.tower W.words.fragment.q X
  letI := NCCR.tower W.words.fragment.q V
  obtain ⟨e⟩ := a.bcl X V i
  haveI := NCCR.Ord.bar_bound k Λ (Y.third hS) X V i hi
  exact e.injective.subsingleton

def koszulStage : ThreeData (presentation W) where
  A := a.transfer.J
  M := a.transfer.M
  t := a.transfer.t
  qi := a.transfer.qi
  m := a.transfer.m
  coords := a.transfer.coords
  fg := fun i hi => NCCR.finite a.transfer.pres (compare W a.booth) a.period
    (node_minus W (Node.compute Y P) a.transfer.pres) i hi.le
  above := above_axis Y hS a
  delta := Y.delta_axis P stable (presentation W) a.bcl

#print axioms above_axis
#print axioms koszulStage
end HigherReconstruction.PeifferBar.Adjoined
