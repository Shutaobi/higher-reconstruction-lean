import HigherReconstruction.PaperJoins.Sec081PaperPhysicalMarkedComparisonFromOwnUAndActualCentralGD

/-! Keep the exact output of the actual own-U physical theorem in
a single dependent witness. No M, A, time cut, symbol family, marked
comparison, qΓ or auxiliary geometry is independently selected.
The original strict theorem produces Nonempty of this witness by
mere elimination of its existing existential and conjunctions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HROriginalKMOriginalCartanBase
open HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open Moment Moment.Transfer Extending Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction Summands
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open Fibre.McKay HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HROriginalKMMarkedP1 Chart HROriginalKMCompletedNoetherianInput
open HROriginalKMSixCompletedContraction HROriginalKMCompletedNoetherianInput
open HROriginalPublishedIndependentCompleted
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] centralAlg local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
  Disk.Ordered.scalars Fibre.MF.scalars central_local
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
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

structure ActualPaperPhysicalCor85Witness81 where
  cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T Vt
  readTime : NativeD5PublishedCentralCutReadsOriginal K c i hi fT P.completedToCentral
    (originalActualCompletedToCentralAffineOnPublishedAtlas81 P) cut
  result :
    let j₀ := P.originalActualPulledStructureInclusion81 Kar
    let p₀ := P.originalActualPulledStructureProjection81 hc Kar
    let sp := P.originalActualPulledStructureSplit81 hc Kar
    let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    Result c M₀
  classA :
    let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar cut
    letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
      nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
        (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
    Classification (centralRing K) A₀
  mckT : Restriction.McKay (P.originalSixKarMarkOnCompletedSheaf81 hc Kar)
  marked :
    let j₀ := P.originalActualPulledStructureInclusion81 Kar
    let p₀ := P.originalActualPulledStructureProjection81 hc Kar
    let sp := P.originalActualPulledStructureSplit81 hc Kar
    let _M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
    letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
    letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
    let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar cut
    letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
      nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
        (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
    MarkedComparison (P.originalActualPublishedCompletedStableSymbols81 hc Kar D) A₀
      (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K))

theorem actualPaperPhysicalCor85WitnessFromOwnOutput81
    (physical :
      let j₀ := P.originalActualPulledStructureInclusion81 Kar
      let p₀ := P.originalActualPulledStructureProjection81 hc Kar
      let sp := P.originalActualPulledStructureSplit81 hc Kar
      let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
      letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
      letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
      letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
      letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
      letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
      ∃ cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T Vt,
        NativeD5PublishedCentralCutReadsOriginal K c i hi fT P.completedToCentral
          (originalActualCompletedToCentralAffineOnPublishedAtlas81 P) cut ∧
        (let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar cut
        letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
          nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
            (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
        Result c M₀ ∧ Classification (centralRing K) A₀ ∧
          Restriction.McKay (P.originalSixKarMarkOnCompletedSheaf81 hc Kar) ∧
          Nonempty (MarkedComparison (P.originalActualPublishedCompletedStableSymbols81 hc Kar D) A₀
            (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K))))) :
    Nonempty (ActualPaperPhysicalCor85Witness81 P hc Kar D fT) := by
  obtain ⟨cut,readTime,result,classA,mckT,⟨marked⟩⟩ := physical
  exact ⟨⟨cut,readTime,result,classA,mckT,marked⟩⟩

#print axioms actualPaperPhysicalCor85WitnessFromOwnOutput81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
