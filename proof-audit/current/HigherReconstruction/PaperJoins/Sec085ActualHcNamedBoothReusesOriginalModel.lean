import HigherReconstruction.PaperJoins.Sec085ActualPaperPhysicalWitnessFactoredBooth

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


/-- Fix E to the literal H_c at the outset. The Booth component supplies
the very same Γ and image as the raw site by reduction, so that no
second set of H_c models or comparison-equivalence can be requested. -/
def actualHcNamedBoothChoicesReuseOriginal85 (ord : Order K Rloc M)
    (raw : ActualCanonicalBoothLowerChoices85 (M:=M) (First.germ c) Perf m)
    (nonpositive : (ActualCanonicalBoothLowerChoices85.toSite (First.germ c) Perf m raw).Nonpositive 3)
    (classification : PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Classification
      (First.germ c) raw.sg raw.Γ)
    (regular : ownBoothCanonicalRegularAction85
      (ActualCanonicalBoothLowerChoices85.toSite (First.germ c) Perf m raw))
    (natural : (First.originalHcOrlovFromSameModels22 c raw.sg raw.Γ raw.original).Natural
      raw.image b.U.mf) :
    ActualCommonZeroNamedBoothSiteChoices85 b (First.germ c) Perf m ord where
  raw := raw
  nonpositive := nonpositive
  classification := classification
  regular := regular
  hcModels := raw.original
  hcNatural := natural

#print axioms actualHcNamedBoothChoicesReuseOriginal85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
