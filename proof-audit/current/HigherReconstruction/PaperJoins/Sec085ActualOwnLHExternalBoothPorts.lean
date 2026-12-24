import HigherReconstruction.PaperJoins.Sec085ActualCommonZeroCanonicalBoothPorts
import HigherReconstruction.PaperJoins.Sec085ActualOneSideOwnMinimalFibreAndTernary
import HigherReconstruction.PaperJoins.Sec053OriginalTwoNCCRsFixedPhiAndThreeDataFromActualTor
import HigherReconstruction.PaperJoins.Sec043SameMinimalSourceCOS35Envelope

/-! Exact external original canonical Booth/Orlov ports without a
chosen NCCR minimal transfer. The actual original LH fibre constructs
that transfer internally on the very same order and ordinary W. The
COS3.5 named data are typed on that exact resulting model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HHBarMap HHBarMap.DGSide
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.Modifying
open PeifferBar.Adjoined.Modifying.Order.NoRollPC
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

private abbrev externalPortsBCLRestriction85 {k Λ : Type}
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
variable [Nontrivial ((Standard.C (Local.BaseRing c) M).A K)]
variable {I : Type} [Fintype I] [DecidableEq I]
variable (E : ResidueDual.Node.Chart.Equation K I (Local.BaseRing c))
variable (Perf : Cat.Perfect.{0,1} K) (m : ResidueDual.Node.Chart.Morse K)
local notation "Rloc" => Local.BaseRing c
local instance : Module.Finite Rloc (FreeComponent.Column Rloc M) :=
  ExactImage.finiteColumn Rloc M

structure ActualCommonZeroExternalBoothPorts85 (ord : Order K Rloc M) where
  site : BoothSite E M Perf m
  nonpositive : site.Nonpositive 3
  classification : PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Classification E site.sg site.Γ
  bcl : externalPortsBCLRestriction85 ((Standard.C Rloc M).data K)
  Q : Type
  [qAdd : AddCommGroup Q]
  [qK : Module K Q]
  [qR : Module Rloc Q]
  [qTower : IsScalarTower K Rloc Q]
  [qInjective : Module.Injective Rloc Q]
  hull : Matlis.Seed K (maximalIdeal Rloc) Q
  iw : NCCR.RightMatlisCY Rloc K (Module.End Rloc (Rloc×M)) Q
  ar : b.U.arInput b.φ
  ld : Model.dualityInput b.φ
  regular : ownBoothCanonicalRegularAction85 site
  orlov : let r := actualOwnBoothAtColumn85 ord site nonpositive classification
    ProbeModel.Orlov (Reduction.equation c) r.sg r.Γ
  natural : let r := actualOwnBoothAtColumn85 ord site nonpositive classification
    orlov.Natural r.image b.U.mf

/-- The same actual original LH source determines the transfer: there is no
independently selected minimal model in the geometric input packet. -/
def actualClosedLiteralTransferFromOwnLH85
    (ord : Order K Rloc M) (lh : Anchor.Local.LHInput K) :
    NCCR.Transfer (presentation ((Standard.C Rloc M).data K)) :=
  literalTransferWithoutGeometry53 ord
    (actualClosedOwnLHFibre85 (K:=K) (c:=c) (M:=M) lh)

def ActualCommonZeroExternalBoothPorts85.toCanonicalPorts85
    {ord : Order K Rloc M}
    (ports : ActualCommonZeroExternalBoothPorts85 b E Perf m ord)
    (lh : Anchor.Local.LHInput K) :
    ActualCommonZeroCanonicalBoothPorts85 b E Perf m ord where
  site := ports.site
  nonpositive := ports.nonpositive
  classification := ports.classification
  transfer := actualClosedLiteralTransferFromOwnLH85 ord lh
  bcl := ports.bcl
  Q := ports.Q
  qAdd := ports.qAdd
  qK := ports.qK
  qR := ports.qR
  qTower := ports.qTower
  qInjective := ports.qInjective
  hull := ports.hull
  iw := ports.iw
  ar := ports.ar
  ld := ports.ld
  regular := ports.regular
  orlov := ports.orlov
  natural := ports.natural

#print axioms actualClosedLiteralTransferFromOwnLH85
#print axioms ActualCommonZeroExternalBoothPorts85.toCanonicalPorts85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end

noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.HHBarMap
open HigherReconstruction.HHBarMap.DGSide
universe u
set_option autoImplicit false

/-- Named COS3.5 + Remark3.3 data on one actual selected model.
The ordinary cohomology action and its marked comparison are not
additional fields. -/
structure SameModelCOS35InputsForPaper85 {k I R : Type u}
    [Field k] [Ring R] [Algebra k R]
    (E : Model k I R) (m : ∀ i,E.m [i] = 0) where
  U : AlgebraDG k
  rho : {p : Words k I →ₗ[k] U.T // Taylor E U.W U.d p}
  adj : ∀ Y : AlgebraDG k, StrictDG U.W U.d Y.W Y.d ≃
    {p : Words k I →ₗ[k] Y.T // Taylor E Y.W Y.d p}
  mate : ∀ (Y : AlgebraDG k) (g : StrictDG U.W U.d Y.W Y.d) (w : List I),
    (adj Y g).val (word w) = g.alg (rho.val (word w))
  unitQuasi : ∀ q : ℤ, Function.Bijective (classes rho.property m q)

theorem SameModelCOS35InputsForPaper85.hasEnvelope
    {k I R : Type u} [Field k] [Ring R] [Algebra k R]
    {E : Model k I R} {m : ∀ i,E.m [i] = 0}
    (h : SameModelCOS35InputsForPaper85 E m) : HasEnvelope E m :=
  hasEnvelope_of_COS35_sameModel43 E m h.U h.rho h.adj h.mate h.unitQuasi

#print axioms SameModelCOS35InputsForPaper85.hasEnvelope
end HigherReconstruction.HHPrimitive.COS
end
