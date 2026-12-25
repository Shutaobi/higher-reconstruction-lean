import HigherReconstruction.PaperJoins.Sec085ActualHcNamedBoothReusesOriginalModel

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
attribute [local instance] First.four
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
variable (Perf : Cat.Perfect.{0,1} K) (m : ResidueDual.Node.Chart.Morse K)
local notation "Rloc" => Local.BaseRing c
local instance : Module.Finite Rloc (FreeComponent.Column Rloc M) :=
  ExactImage.finiteColumn Rloc M



private abbrev hcActualBCLAt85 {k Λ : Type}
    [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0] :=
  NCCR.Restriction (presentation W) W.words.fragment.q

/-- Raw data on this original H_c only. No second singularity model,
    second equation, chosen Orlov route, completed 8.5 port, stable
    isomorphism or assertion on arbitrary formal sites is supplied. -/
structure ActualHcStrictLowerChoices85 (ord : Order K Rloc M) where
  raw : ActualCanonicalBoothLowerChoices85 (M:=M) (First.germ c) Perf m
  nonpositive : (ActualCanonicalBoothLowerChoices85.toSite (First.germ c) Perf m raw).Nonpositive 3
  classification : PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Classification
    (First.germ c) raw.sg raw.Γ
  regular : ownBoothCanonicalRegularAction85
    (ActualCanonicalBoothLowerChoices85.toSite (First.germ c) Perf m raw)
  natural : (First.originalHcOrlovFromSameModels22 c raw.sg raw.Γ raw.original).Natural
    raw.image b.U.mf
  bcl : hcActualBCLAt85 ((Standard.C Rloc M).data K)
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

def ActualHcStrictLowerChoices85.toIndependent {ord : Order K Rloc M}
    (x : ActualHcStrictLowerChoices85 b Perf m ord) :
    ActualCommonZeroIndependentBoothChoices85 b (First.germ c) Perf m ord where
  core := actualHcNamedBoothChoicesReuseOriginal85 b Perf m ord x.raw
    x.nonpositive x.classification x.regular x.natural
  bcl := x.bcl
  Q := x.Q
  qAdd := x.qAdd
  qK := x.qK
  qR := x.qR
  qTower := x.qTower
  qInjective := x.qInjective
  hull := x.hull
  iw := x.iw
  ar := x.ar
  ld := x.ld

#print axioms ActualHcStrictLowerChoices85.toIndependent
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
