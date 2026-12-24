import HigherReconstruction.PaperJoins.Sec085ActualClosedSideFromOwnBoothAndOrlov
import HigherReconstruction.PaperJoins.Sec085ActualOrderFromOwnPhysicalResult
import HigherReconstruction.PaperJoins.Sec085ActualOwnBoothCanonicalRegularAction
import HigherReconstruction.FZFibre

/-! On one actual physical Result and its actual common zero marked
comparison, use the order reconstructed from that result, the original
Booth free column, and the canonical degree-zero action. The presented
diagram is the literal common scalar fibre. Neither an auxiliary
order, an arbitrary onCoefficients proof, nor a presentation is chosen. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HHBarMap HHBarMap.DGSide
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.Modifying
open Fibre.McKay IsLocalRing
open PrimeGrowth Characteristic.K.HExt.Polar
open FiniteQuotient.Recognition.Periodic
open ResidueDual PeifferLinear PeifferBridge TwoTerm
open Fibre.MF.ProbeModel
attribute [local instance] Ordered.scalars tower
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] Fibre.MF.scalars local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

private abbrev actualCommonZeroBCLRestriction85 {k Λ : Type}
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
variable (b : MarkedComparison s A
  (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K)))
variable (hilb : MOV.Hilbert
  (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K)))
variable [Nontrivial ((Standard.C (Local.BaseRing c) M).A K)]
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : ResidueDual.Node.Chart.Equation K I (Local.BaseRing c)}
variable {Perf : Cat.Perfect.{0,1} K} {m : ResidueDual.Node.Chart.Morse K}
local notation "Rloc" => Local.BaseRing c
local instance : Module.Finite Rloc (FreeComponent.Column Rloc M) :=
  ExactImage.finiteColumn Rloc M

def originalActualClosedSideFromOwnResultAndCommonZero85
    (result : Result c M) (classA : McKayClass K A)
    (noFree : IsEmpty (Corner Rloc M)) (serre : Height.Serre (S K))
    (sa : BoothSite E M Perf m)
    (pa : sa.Nonpositive 3)
    (oa : PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Classification E sa.sg sa.Γ)
    (transfer : NCCR.Transfer (presentation ((Standard.C Rloc M).data K)))
    (bcl : actualCommonZeroBCLRestriction85 ((Standard.C Rloc M).data K))
    (Q : Type) [AddCommGroup Q] [Module K Q] [Module Rloc Q]
    [IsScalarTower K Rloc Q] [Module.Injective Rloc Q]
    (hull : Matlis.Seed K (maximalIdeal Rloc) Q)
    (iw : NCCR.RightMatlisCY Rloc K (Module.End Rloc (Rloc×M)) Q)
    (ar : b.U.arInput b.φ) (ld : Model.dualityInput b.φ)
    (read : ownBoothCanonicalRegularAction85 sa) :
    let p := HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.presented (0:K)
    let ord : Order K Rloc M :=
      originalActualOrderFromOwnPhysicalResult85 b p result classA noFree serre
    let r : FreeComponent.AtColumn Perf Rloc M := actualOwnBoothAtColumn85 ord sa pa oa
    ∀ (o : ProbeModel.Orlov (Reduction.equation c) r.sg r.Γ)
      (_natural : o.Natural r.image b.U.mf),
      ActualClosedSide85 b p hilb := by
  intro p ord r o natural
  exact originalActualClosedSideFromOwnBoothAndOrlov85 b p hilb result classA
    ord sa pa oa transfer bcl Q hull iw ar ld o natural
    (ownBoothOnActualCoefficientsFromCanonicalRegularAction85 ord sa pa oa read)

#print axioms originalActualClosedSideFromOwnResultAndCommonZero85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
