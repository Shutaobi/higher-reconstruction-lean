import HigherReconstruction.PaperJoins.Sec085ActualClosedSideFromOwnResultAndCommonZero
import HigherReconstruction.PaperJoins.Sec085ActualCommonZeroCanonicalBoothPorts

/-! A one-side prepared physical input, whose scalar dictionaries,
own Result, marked comparison and canonical Booth ports have already
been typed. Its order and actual closed Side are DEFINITIONS of those
same fields, not extra choices. The same-P physical witness constructor
provides all fields before pairing; a two-side theorem need not
re-elaborate concrete Kar module families in its own header. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.Modifying
open Fibre.McKay IsLocalRing
open ResidueDual.Node.Chart OneCurve.Four
attribute [local instance] Ordered.scalars tower
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] Fibre.MF.scalars local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
attribute [local instance] Series.isLocal Series.isNoetherian MarkedData.complete
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 140000

variable {K : Type} [Field K] [CharZero K] {c : K}
variable {I : Type} [Fintype I] [DecidableEq I]
variable (Eq : ResidueDual.Node.Chart.Equation K I (Local.BaseRing c))
variable (Perf : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} K)
variable (m : ResidueDual.Node.Chart.Morse K)
structure PreparedActualCor85Side85 where
  M : Type
  [addM : AddCommGroup M]
  [baseM : Module (Local.BaseRing c) M]
  [groundM : Module K M]
  [groundTower : IsScalarTower K (Local.BaseRing c) M]
  [ambientM : Module (S K) M]
  [ambientTower : IsScalarTower (S K) (Local.BaseRing c) M]
  [finiteM : Module.Finite (Local.BaseRing c) M]
  [domainR : IsDomain (Local.BaseRing c)]
  [finiteEnd : Module.Finite (Local.BaseRing c)
    (Module.End (Local.BaseRing c) ((Local.BaseRing c)×M))]
  [ordNontrivial : Nontrivial ((Standard.C (Local.BaseRing c) M).A K)]
  A : V → Type
  [addA : ∀ j,AddCommGroup (A j)]
  [modA : ∀ j,Module (centralRing K) (A j)]
  symbols : Symbols (Stable (Local.BaseRing c) M)
  marked : MarkedComparison symbols A
    (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K))
  result : Result c M
  classA : McKayClass K A
  noFree : IsEmpty (Corner (Local.BaseRing c) M)
  serre : Height.Serre (S K)
  hilb : MOV.Hilbert
    (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K))
  ports : ActualCommonZeroCanonicalBoothPorts85 marked Eq Perf m
    (originalActualOrderFromOwnPhysicalResult85 marked
      (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.presented (0:K))
      result classA noFree serre)

attribute [instance] PreparedActualCor85Side85.addM PreparedActualCor85Side85.baseM
  PreparedActualCor85Side85.groundM PreparedActualCor85Side85.groundTower
  PreparedActualCor85Side85.ambientM PreparedActualCor85Side85.ambientTower
  PreparedActualCor85Side85.finiteM
  PreparedActualCor85Side85.finiteEnd PreparedActualCor85Side85.ordNontrivial
  PreparedActualCor85Side85.addA PreparedActualCor85Side85.modA

namespace PreparedActualCor85Side85
variable {Eq Perf m} (X : PreparedActualCor85Side85 Eq Perf m)

def ownOrder :
    letI := X.domainR
    Order K (Local.BaseRing c) X.M := by
  letI := X.domainR
  exact originalActualOrderFromOwnPhysicalResult85 X.marked
    (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.presented (0:K))
    X.result X.classA X.noFree X.serre

def ownSide :
    letI := X.domainR
    ActualClosedSide85 X.marked
      (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.presented (0:K)) X.hilb := by
  letI := X.domainR
  letI := X.ports.qAdd
  letI := X.ports.qK
  letI := X.ports.qR
  letI := X.ports.qTower
  letI := X.ports.qInjective
  exact originalActualClosedSideFromOwnResultAndCommonZero85 X.marked X.hilb
    X.result X.classA X.noFree X.serre X.ports.site X.ports.nonpositive X.ports.classification
    X.ports.transfer X.ports.bcl X.ports.Q X.ports.hull X.ports.iw
    X.ports.ar X.ports.ld X.ports.regular X.ports.orlov X.ports.natural

def ownEnvelope : Prop :=
  letI := X.domainR
  COS.HasEnvelope X.ports.transfer.M X.ports.transfer.m

theorem ownSideEnvelope (cos : X.ownEnvelope) :
    letI := X.domainR
    COS.HasEnvelope X.ownSide.nccr.transfer.M X.ownSide.nccr.transfer.m := by
  letI := X.domainR
  exact cos

end PreparedActualCor85Side85
#print axioms PreparedActualCor85Side85.ownOrder
#print axioms PreparedActualCor85Side85.ownSide
#print axioms PreparedActualCor85Side85.ownSideEnvelope
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
