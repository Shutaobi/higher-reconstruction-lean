import HigherReconstruction.PaperJoins.Sec085ActualPaperPhysicalWitnessNamedBoothPorts
import HigherReconstruction.PaperJoins.Sec085SameModelCOS35FromPublishedUnit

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
variable {I : Type} [Fintype I] [DecidableEq I]
variable (E : ResidueDual.Node.Chart.Equation K I (Local.BaseRing c))
variable (Perf : Cat.Perfect.{0,1} K) (m : ResidueDual.Node.Chart.Morse K)

def actualPaperPhysicalWitnessPublishedCOS35Input85 (lh : Anchor.Local.LHInput K) : Prop :=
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
  let tr := actualClosedLiteralTransferFromOwnLH85 ord lh
  HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress.originalCOS35At43 tr.M tr.m

set_option maxHeartbeats 2200000 in
/-- No second choice of LH model: every index is from the actual physical
witness's own complement/order as in the original consumer. -/
def actualPaperPhysicalWitnessCOS35FromPublishedUnit85
    (lh : Anchor.Local.LHInput K)
    (h : actualPaperPhysicalWitnessPublishedCOS35Input85 W serre lh) :
    actualPaperPhysicalWitnessCOS35Inputs85 W serre lh := by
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
  let tr := actualClosedLiteralTransferFromOwnLH85 ord lh
  exact SameModelCOS35InputsForPaper85.ofPublishedUnit85 tr.M tr.m h

#print axioms actualPaperPhysicalWitnessCOS35FromPublishedUnit85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
