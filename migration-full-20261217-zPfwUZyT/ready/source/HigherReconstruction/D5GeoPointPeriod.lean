import HigherReconstruction.D5GeoAdjoinedPair
import HigherReconstruction.PeifferOrdNCCR
/-! The §5.3 external inputs prior to introduction of a periodicity
unit. The required degree −2 unit is derived, not chosen independently
of the marked §8 comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace PeriodFold
open PeifferBar PeifferBar.Adjoined
open HHPrimitive HHBarMap HHBarMap.DGSide COS Periodic
open PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

open ResidueDual IsLocalRing
variable (T : Type u) [CommRing T] [Algebra k T] [Algebra T Λ] [IsScalarTower k T Λ]
  [IsLocalRing T] [Nontrivial Λ]

structure BeforePeriod where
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

attribute [local instance] BeforePeriod.addE BeforePeriod.fieldE BeforePeriod.baseE
  BeforePeriod.scalarE BeforePeriod.injectE

def Period.reverse {L : AlgebraDG k} (p : Period L) : PeriodUnit L (-2) :=
  ⟨p.y,p.x,p.yx,p.xy⟩

namespace BeforePeriod
variable {W T} (a : BeforePeriod W T) (p : Period a.L)

def insert : OrdinaryNCCR W T where
  transfer := a.transfer
  bcl := a.bcl
  third := a.third
  E := a.E
  hull := a.hull
  iw := a.iw
  L := a.L
  booth := a.booth
  period := p.reverse

omit [IsScalarTower k T Λ] in
theorem chosen_inverse : (a.insert p).period.x = p.y := rfl

omit [IsScalarTower k T Λ] in
theorem chosen_positive : (a.insert p).period.y = p.x := rfl

end BeforePeriod
end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
