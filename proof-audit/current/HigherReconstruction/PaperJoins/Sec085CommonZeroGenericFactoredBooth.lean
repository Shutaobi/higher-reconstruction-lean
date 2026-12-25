import HigherReconstruction.PaperJoins.Sec085ActualPaperPhysicalWitnessNamedBoothPorts
import HigherReconstruction.PaperJoins.Sec081D5OriginalHcChosenBoothSameOrlovModels
import HigherReconstruction.PaperJoins.Sec085CanonicalBoothSiteFromLowerChoices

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

private abbrev actualFactoredBCLRestriction85 {k Λ : Type}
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


/-- Actual raw site selection and exact literature statements ON THAT SITE.
The geometric Orlov object is not separately chosen: the actual H_c
models over the site's Γ are used to construct it. The named degree-zero
naturality theorem refers to marks on the actual maps. -/
structure ActualCommonZeroNamedBoothSiteChoices85 (ord : Order K Rloc M) where
  raw : ActualCanonicalBoothLowerChoices85 (M:=M) E Perf m
  nonpositive : (ActualCanonicalBoothLowerChoices85.toSite E Perf m raw).Nonpositive 3
  classification : PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Classification E raw.sg raw.Γ
  regular : ownBoothCanonicalRegularAction85 (ActualCanonicalBoothLowerChoices85.toSite E Perf m raw)
  hcModels : let r := actualOwnBoothAtColumn85 ord (ActualCanonicalBoothLowerChoices85.toSite E Perf m raw) nonpositive classification
    PeifferBar.Adjoined.Modifying.OneCurve.Four.Models (First.germ c) r.sg r.Γ
  hcNatural : let r := actualOwnBoothAtColumn85 ord (ActualCanonicalBoothLowerChoices85.toSite E Perf m raw) nonpositive classification
    (First.originalHcOrlovFromSameModels22 c r.sg r.Γ hcModels).Natural r.image b.U.mf

/-- Ordinary Λ restriction and right Matlis CY, plus actual AR/LD on
the previously determined geometric mark. These are independent named
literature choices, not a supplied physical result or derived path. -/
structure ActualCommonZeroIndependentBoothChoices85 (ord : Order K Rloc M) where
  core : ActualCommonZeroNamedBoothSiteChoices85 b E Perf m ord
  bcl : actualFactoredBCLRestriction85 ((Standard.C Rloc M).data K)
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

/-- Build the actual original receiver, deriving the physical Orlov
choice on the same free column and preserving every literal map. -/
def ActualCommonZeroIndependentBoothChoices85.toExternalPorts
    {ord : Order K Rloc M}
    (x : ActualCommonZeroIndependentBoothChoices85 b E Perf m ord) :
    ActualCommonZeroExternalBoothPorts85 b E Perf m ord where
  site := ActualCanonicalBoothLowerChoices85.toSite E Perf m x.core.raw
  nonpositive := x.core.nonpositive
  classification := x.core.classification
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
  regular := x.core.regular
  orlov := First.originalHcOrlovFromSameModels22 c _ _ x.core.hcModels
  natural := x.core.hcNatural

#print axioms ActualCommonZeroIndependentBoothChoices85.toExternalPorts
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
