import HigherReconstruction.PaperJoins.Sec085ActualOwnOrlovReducedPathAndOver
import HigherReconstruction.PaperJoins.Sec085ActualCitedOnOwnOriginalBoothSite
import HigherReconstruction.PaperJoins.Sec085ActualOwnBoothAtColumn

/-! The actual same-side Corollary 8.5 closure from its own physical
Result/Mark and the exact original Booth site. The ordinary Cited packet
is DEFINED from that site's free component. Its reduced Orlov path and
its marked read yield Over on that very packet, rather than a caller's
arbitrary reduced path or a second Booth equivalence. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HHBarMap HHBarMap.DGSide
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined
open Fibre.McKay
attribute [local instance] Ordered.scalars tower
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] Fibre.MF.scalars local_ring noeth
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
open PeifferBar.Adjoined.Modifying
open PrimeGrowth Characteristic.K.HExt.Polar IsLocalRing
open FiniteQuotient.Recognition.Periodic
open ResidueDual PeifferLinear PeifferBridge TwoTerm
open Fibre.MF.ProbeModel
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
private abbrev sameActualSideCitedRestrictionType85 {k Λ : Type}
    [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0] :=
  NCCR.Restriction (presentation W) W.words.fragment.q

variable {K : Type} [Field K] [CharZero K] {c : K}
variable {M : Type} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
  [IsScalarTower K (Local.BaseRing c) M] [Module.Finite (Local.BaseRing c) M]
variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
variable [IsDomain (Local.BaseRing c)]
variable {s : Symbols (Stable (Local.BaseRing c) M)}
variable {A : V→Type} [∀ j,AddCommGroup (A j)] [∀ j,Module (centralRing K) (A j)]
variable {P : Type} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}
variable (b : MarkedComparison s A D) (p : Presented D) (hilb : MOV.Hilbert D)
variable [Nontrivial ((Standard.C (Local.BaseRing c) M).A K)]
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : ResidueDual.Node.Chart.Equation K I (Local.BaseRing c)}
variable {Perf : Cat.Perfect.{0,1} K} {m : ResidueDual.Node.Chart.Morse K}
local notation "Rloc" => Local.BaseRing c
local instance : Module.Finite Rloc (FreeComponent.Column Rloc M) :=
  ExactImage.finiteColumn Rloc M

def originalActualClosedSideFromOwnBoothAndOrlov85
    (result : Result c M) (classA : McKayClass K A)
    (ord : Order K Rloc M) (sa : BoothSite E M Perf m)
    (pa : sa.Nonpositive 3) (oa : PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Classification E sa.sg sa.Γ)
    (transfer : NCCR.Transfer (presentation ((Standard.C Rloc M).data K)))
    (bcl : sameActualSideCitedRestrictionType85 ((Standard.C Rloc M).data K))
    (Q : Type) [AddCommGroup Q] [Module K Q] [Module Rloc Q]
    [IsScalarTower K Rloc Q] [Module.Injective Rloc Q]
    (hull : Matlis.Seed K (maximalIdeal Rloc) Q)
    (iw : NCCR.RightMatlisCY Rloc K (Module.End Rloc (Rloc×M)) Q)
    (ar : b.U.arInput b.φ) (ld : Model.dualityInput b.φ) :
    let r : FreeComponent.AtColumn Perf Rloc M := actualOwnBoothAtColumn85 ord sa pa oa
    ∀ (o : ProbeModel.Orlov (Reduction.equation c) r.sg r.Γ)
      (_natural : o.Natural r.image b.U.mf) (_on : r.onCoefficients),
      ActualClosedSide85 b p hilb := by
  intro r o natural on
  let cite := actualCitedOnOwnOriginalBoothSite85 ord sa pa oa transfer bcl Q hull iw
  have hz := originalActualOwnOrlovReducedPathAndOver85 b p hilb r o natural on
  let z := Classical.choose hz
  have over := (Classical.choose_spec hz).2
  exact actualClosedSideOfCited85 b p hilb result classA cite (r.fromReduced z) over ar ld

#print axioms originalActualClosedSideFromOwnBoothAndOrlov85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
