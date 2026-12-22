import HigherReconstruction.PeifferOrdNCCR

/-! # Named comparison inputs remaining after computing gldim -/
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

structure DgWitness where
  transfer : NCCR.Transfer (presentation W)
  bcl : NCCR.Restriction (presentation W) W.words.fragment.q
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

attribute [instance] DgWitness.addE DgWitness.fieldE DgWitness.baseE DgWitness.scalarE DgWitness.injectE



variable {T W}
def DgWitness.withBound
    (d : DgWitness W T) (g : FiniteQuotient.ThirdProjective Λᵐᵒᵖ) :
    OrdinaryNCCR W T where
  transfer := d.transfer
  bcl := d.bcl
  third := g
  E := d.E
  hull := d.hull
  iw := d.iw
  L := d.L
  booth := d.booth
  period := d.period

#print axioms DgWitness.withBound
end HigherReconstruction.PeifferBar.Adjoined

