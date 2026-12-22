import HigherReconstruction.D5GeoPointPeriod
/-! The non-finiteness part of the external input. Do not ask for
projectivity of third syzygies or choose a period. -/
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

structure Cited where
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

attribute [local instance] Cited.addE Cited.fieldE Cited.baseE
  Cited.scalarE Cited.injectE


def Cited.attach {W : HAdjoin.Data k Λ} [Nontrivial W.words.fragment.H0]
    (a : Cited W T) (d : FiniteQuotient.ThirdProjective Λᵐᵒᵖ) : BeforePeriod W T where
  transfer := a.transfer
  bcl := a.bcl
  third := d
  E := a.E
  hull := a.hull
  iw := a.iw
  L := a.L
  booth := a.booth

end PeriodFold
end HigherReconstruction.D5Contact.Formal.Geometry
