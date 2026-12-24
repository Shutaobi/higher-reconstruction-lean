import HigherReconstruction.PaperJoins.Sec081ActualPaperPhysicalCor85WitnessFromOwnOutput
import HigherReconstruction.PaperJoins.Sec081ActualPublishedMarkedComplementNoFree
import HigherReconstruction.PaperJoins.Sec081ActualPublishedMarkedComplementFiniteEnd
import HigherReconstruction.PaperJoins.Sec085PreparedActualCor85Side

/-! The prepared Cor85 side from exactly one actual own-U physical
witness. Its M/A dictionaries, marked comparison, result and complete
McKay frame are those of that witness and same P, hc, Kar, D, cut.
No hidden free line and finite End are actual proved outputs. The
canonical named ports are dependent on the very same derived order. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HigherReconstruction.FiniteQuotient HigherReconstruction.FiniteQuotient.Standard
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open HROriginalKMSixCompletedContraction
open Moment Moment.Transfer Extending Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction
open Moment.Disk
open HigherReconstruction.D5Contact.Formal
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.Modifying
open Fibre.McKay IsLocalRing PrimeGrowth Characteristic.K.HExt.Polar
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open ResidueDual PeifferLinear PeifferBridge TwoTerm
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
attribute [local instance] Disk.Ordered.scalars Disk.tower Fibre.MF.scalars local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

variable {K : Type} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (hc : P.oldToCompleted.IsCanonicalPullbackUnit)
variable (Kar : NativeActualOriginalKarMarkedChoice U)
variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)
variable (fT : ∀ a,NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (w : ActualPaperPhysicalCor85Witness81 P hc Kar D fT)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : ResidueDual.Node.Chart.Equation K I (Local.BaseRing c)}
variable {Perf : Cat.Perfect.{0,1} K} {m : ResidueDual.Node.Chart.Morse K}

def actualPreparedCor85SideOfWitness81
    (hilb : MOV.Hilbert
      (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K)))
    (serre : Height.Serre (HigherReconstruction.D5Contact.Formal.S K)) :
    let j₀ := P.originalActualPulledStructureInclusion81 Kar
    let p₀ := P.originalActualPulledStructureProjection81 hc Kar
    let sp := P.originalActualPulledStructureSplit81 hc Kar
    let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
    letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
    letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
    let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar w.cut
    letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
      nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
        (P.originalActualPublishedReducedKarSummand81 hc Kar w.cut j).summand
    let nf := P.originalActualPublishedMarkedComplementNoFree81 hc Kar D w.mckT
    letI : Module.Finite (Local.BaseRing c) M₀ := w.result.1
    letI : Nontrivial M₀ := by
      rcases subsingleton_or_nontrivial M₀ with h|h
      · exact (w.result.2.1 (Module.Free.of_subsingleton _ _)).elim
      · exact h
    letI : Nontrivial ((Standard.C (Local.BaseRing c) M₀).A K) := Standard.nonzero K nf
    letI : IsDomain (Local.BaseRing c) := (Local.normal_of_serre c serre).1
    letI : Module.Finite (Local.BaseRing c) (Module.End (Local.BaseRing c) ((Local.BaseRing c)×M₀)) :=
      P.originalActualPublishedMarkedComplementFiniteEnd81 hc Kar D
    let ord := originalActualOrderFromOwnPhysicalResult85 w.marked
      (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.presented (0:K))
      w.result w.classA nf serre
    ∀ (_ports : ActualCommonZeroCanonicalBoothPorts85 w.marked E Perf m ord),
      Disk.PreparedActualCor85Side85 E Perf m :=
  let j₀ := P.originalActualPulledStructureInclusion81 Kar
  let p₀ := P.originalActualPulledStructureProjection81 hc Kar
  let sp := P.originalActualPulledStructureSplit81 hc Kar
  let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar w.cut
  letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
      (P.originalActualPublishedReducedKarSummand81 hc Kar w.cut j).summand
  let nf := P.originalActualPublishedMarkedComplementNoFree81 hc Kar D w.mckT
  letI : Module.Finite (Local.BaseRing c) M₀ := w.result.1
  letI : Nontrivial M₀ := by
    rcases subsingleton_or_nontrivial M₀ with h|h
    · exact (w.result.2.1 (Module.Free.of_subsingleton _ _)).elim
    · exact h
  letI : Nontrivial ((Standard.C (Local.BaseRing c) M₀).A K) := Standard.nonzero K nf
  letI : IsDomain (Local.BaseRing c) := (Local.normal_of_serre c serre).1
  letI : Module.Finite (Local.BaseRing c) (Module.End (Local.BaseRing c) ((Local.BaseRing c)×M₀)) :=
    P.originalActualPublishedMarkedComplementFiniteEnd81 hc Kar D
  let _ord := originalActualOrderFromOwnPhysicalResult85 w.marked
    (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.presented (0:K))
    w.result w.classA nf serre
  fun ports =>
    { M := M₀
      addM := inferInstance
      baseM := inferInstance
      groundM := inferInstance
      groundTower := inferInstance
      ambientM := inferInstance
      ambientTower := inferInstance
      finiteM := inferInstance
      domainR := inferInstance
      finiteEnd := inferInstance
      ordNontrivial := inferInstance
      A := A₀
      addA := inferInstance
      modA := inferInstance
      symbols := P.originalActualPublishedCompletedStableSymbols81 hc Kar D
      marked := w.marked
      result := w.result
      classA := w.classA
      noFree := nf
      serre := serre
      hilb := hilb
      ports := ports }

#print axioms actualPreparedCor85SideOfWitness81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
