import HigherReconstruction.PeifferOrdBound
import HigherReconstruction.PeifferNCCRInput

/-! # Named external algebraic inputs to the geometric comparison
The sole global-dimension premise is ordinary right third-syzygy
projectivity. In particular no vanishing for bar Ext is supplied. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

open ResidueDual IsLocalRing
variable (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
  [IsLocalRing T] [Nontrivial Λ]

structure OrdinaryNCCR where
  transfer : NCCR.Transfer (presentation W)
  bcl : NCCR.Restriction (presentation W) W.words.fragment.q
  third : FiniteQuotient.ThirdProjective Λᵐᵒᵖ
  E : Type u
  [addE : AddCommGroup E]
  [fieldE : Module k E]
  [baseE : Module T E]
  [scalarE : IsScalarTower k T E]
  [injectE : Module.Injective T E]
  hull : Matlis.Seed k (maximalIdeal T) E
  iw : NCCR.RightMatlisCY T k Λ E
  L : AlgebraDG k
  booth : Booth (full W) L
  period : PeriodUnit L (-2)

attribute [instance] OrdinaryNCCR.addE OrdinaryNCCR.fieldE OrdinaryNCCR.baseE OrdinaryNCCR.scalarE OrdinaryNCCR.injectE


namespace OrdinaryNCCR
variable {W T} (n : OrdinaryNCCR W T)

def inputs : Inputs W T where
  transfer := n.transfer
  bcl := n.bcl
  dimension := NCCR.Ord.bar_bound k Λ n.third
  E := n.E
  hull := n.hull
  iw := n.iw
  L := n.L
  booth := n.booth
  period := n.period

variable [IsNoetherianRing T] [Module.Finite T Λ]
include n in
omit [IsScalarTower k T Λ] in
theorem ordinary_resolution : FiniteQuotient.ThreeBound T Λᵐᵒᵖ :=
  FiniteQuotient.ThirdProjective.finite Λᵐᵒᵖ T n.third

#print axioms inputs
#print axioms ordinary_resolution
end OrdinaryNCCR
end HigherReconstruction.PeifferBar.Adjoined

