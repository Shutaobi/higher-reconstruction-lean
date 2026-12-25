import HigherReconstruction.PaperJoins.Sec085ActualPaperPhysicalWitnessHcStrictLowerChoices

/-! Only the ordinary independently cited BCL, right Matlis CY, AR and LD
after a genuine native H_c core has been constructed. The continuation
does not contain a BoothSite, a Gamma model, a chosen Q or any asserted
regular action. The same actual physical W, order and marked complement
remain fixed while the core and these named facts are consumed. -/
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
open HigherReconstruction.PointRecovery.Morita Characteristic.K.HExt.Polar.BRTV
open Characteristic.K.HExt.Polar.BRTV.Fibre
open Periodic.Cat Periodic.Cat.DG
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




private abbrev actualHcAfterCoreBCL85 {k Λ : Type} [Field k] [Ring Λ] [Algebra k Λ]
    [Nontrivial Λ] (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0] :=
  NCCR.Restriction (presentation W) W.words.fragment.q

structure ActualHcAfterCoreNamedLiterature85 where
  bcl : actualHcAfterCoreBCL85 ((Standard.C Rloc M).data K)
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

def ActualHcAfterCoreNamedLiterature85.toIndependent
    (x : ActualHcAfterCoreNamedLiterature85 b)
    {ord : Order K Rloc M}
    (core : ActualCommonZeroNamedBoothSiteChoices85 b (First.germ c) Perf m ord) :
    ActualCommonZeroIndependentBoothChoices85 b (First.germ c) Perf m ord where
  core := core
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

#print axioms ActualHcAfterCoreNamedLiterature85.toIndependent
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.Modifying
open Fibre.McKay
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
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
variable {K : Type} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable {P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt)}
variable {hc : P.oldToCompleted.IsCanonicalPullbackUnit}
variable {Kar : NativeActualOriginalKarMarkedChoice U}
variable {D : NativeD5PublishedCompletedExactTraceInputs K c i hi T}
variable {fT : ∀ a,NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a)}
variable (W : NativeD5WholeCentralSameOriginalUnits.ActualPaperPhysicalCor85Witness81 P hc Kar D fT)
variable (serre : Height.Serre (HigherReconstruction.D5Contact.Formal.S K))
variable (Perf : Cat.Perfect.{0,1} K) (m : ResidueDual.Node.Chart.Morse K)

/-- The exact type of the native core after assembling the actual W. -/
def actualPaperPhysicalWitnessHcNativeCore85 : Type _ :=
  let j₀ := P.originalActualPulledStructureInclusion81 Kar
  let p₀ := P.originalActualPulledStructureProjection81 hc Kar
  let sp := P.originalActualPulledStructureSplit81 hc Kar
  let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar W.cut
  letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
      (P.originalActualPublishedReducedKarSummand81 hc Kar W.cut j).summand
  let nf := P.originalActualPublishedMarkedComplementNoFree81 hc Kar D W.mckT
  letI : Module.Finite (Local.BaseRing c) M₀ := W.result.1
  letI : Nontrivial M₀ := by
    rcases subsingleton_or_nontrivial M₀ with h|h
    · exact (W.result.2.1 (Module.Free.of_subsingleton _ _)).elim
    · exact h
  letI : IsDomain (Local.BaseRing c) := (Local.normal_of_serre c serre).1
  letI : Nontrivial ((Standard.C (Local.BaseRing c) M₀).A K) := Standard.nonzero K nf
  let p := HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.presented (0:K)
  let ord : Order K (Local.BaseRing c) M₀ :=
    originalActualOrderFromOwnPhysicalResult85 W.marked p W.result W.classA nf serre
  ActualCommonZeroNamedBoothSiteChoices85 W.marked (First.germ c) Perf m ord

/-- The independent remaining literature input, before or after construction
of the core, on this precise original W. It does not ask for a given core. -/
def actualPaperPhysicalWitnessHcAfterCoreNamedLiterature85 : Type _ :=
  let j₀ := P.originalActualPulledStructureInclusion81 Kar
  let p₀ := P.originalActualPulledStructureProjection81 hc Kar
  let sp := P.originalActualPulledStructureSplit81 hc Kar
  let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar W.cut
  letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
      (P.originalActualPublishedReducedKarSummand81 hc Kar W.cut j).summand
  let nf := P.originalActualPublishedMarkedComplementNoFree81 hc Kar D W.mckT
  letI : Module.Finite (Local.BaseRing c) M₀ := W.result.1
  letI : Nontrivial M₀ := by
    rcases subsingleton_or_nontrivial M₀ with h|h
    · exact (W.result.2.1 (Module.Free.of_subsingleton _ _)).elim
    · exact h
  letI : IsDomain (Local.BaseRing c) := (Local.normal_of_serre c serre).1
  letI : Nontrivial ((Standard.C (Local.BaseRing c) M₀).A K) := Standard.nonzero K nf
  ActualHcAfterCoreNamedLiterature85 W.marked

/-- Combine the internally constructed core and the independent remaining
literature using the already proved same-physical-witness receiver. -/
def actualPaperPhysicalWitnessHcBoothFromNativeCoreAndLiterature85
    (core : actualPaperPhysicalWitnessHcNativeCore85 W serre Perf m)
    (x : actualPaperPhysicalWitnessHcAfterCoreNamedLiterature85 W) :
    actualPaperPhysicalWitnessExternalBoothPorts85 W serre (First.germ c) Perf m := by
  let j₀ := P.originalActualPulledStructureInclusion81 Kar
  let p₀ := P.originalActualPulledStructureProjection81 hc Kar
  let sp := P.originalActualPulledStructureSplit81 hc Kar
  let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar W.cut
  letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
      (P.originalActualPublishedReducedKarSummand81 hc Kar W.cut j).summand
  let nf := P.originalActualPublishedMarkedComplementNoFree81 hc Kar D W.mckT
  letI : Module.Finite (Local.BaseRing c) M₀ := W.result.1
  letI : Nontrivial M₀ := by
    rcases subsingleton_or_nontrivial M₀ with h|h
    · exact (W.result.2.1 (Module.Free.of_subsingleton _ _)).elim
    · exact h
  letI : IsDomain (Local.BaseRing c) := (Local.normal_of_serre c serre).1
  letI : Nontrivial ((Standard.C (Local.BaseRing c) M₀).A K) := Standard.nonzero K nf
  let p := HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.presented (0:K)
  let ord : Order K (Local.BaseRing c) M₀ :=
    originalActualOrderFromOwnPhysicalResult85 W.marked p W.result W.classA nf serre
  exact actualPaperPhysicalWitnessBoothFromIndependentChoices85 W serre (First.germ c) Perf m
    (ActualHcAfterCoreNamedLiterature85.toIndependent (M:=M₀) W.marked Perf m x (ord:=ord) core)

#print axioms actualPaperPhysicalWitnessHcBoothFromNativeCoreAndLiterature85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
