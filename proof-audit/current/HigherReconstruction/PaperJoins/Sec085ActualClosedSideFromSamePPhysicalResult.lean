import HigherReconstruction.PaperJoins.Sec081PaperPhysicalMarkedComparisonFromOwnUAndActualCentralGD
import HigherReconstruction.PaperJoins.Sec081ActualPublishedMarkedComplementNoFree
import HigherReconstruction.PaperJoins.Sec081ActualPublishedMarkedComplementFiniteEnd
import HigherReconstruction.PaperJoins.Sec085ActualClosedSideFromOwnResultAndCommonZero

/-! Consume the same literal physical output of the actual own-U
construction. Its module, ground and ambient scalar structures,
five central modules, symbols and marked comparison are fixed by
P, hc, Kar, D and the actual cut. The complete actual McKay frame
produces noFree, and the exact common-zero Side uses the same
Result and original canonical Booth/Orlov source. -/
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
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 260000

private abbrev actualSamePPhysicalBCLRestriction85 {k Λ : Type}
    [Field k] [Ring Λ] [Algebra k Λ] [Nontrivial Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0] :=
  NCCR.Restriction (presentation W) W.words.fragment.q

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
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T Vt)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : ResidueDual.Node.Chart.Equation K I (Local.BaseRing c)}
variable {Perf : Cat.Perfect.{0,1} K} {m : ResidueDual.Node.Chart.Morse K}
variable (Q : Type) [AddCommGroup Q] [Module K Q] [Module (Local.BaseRing c) Q]
  [IsScalarTower K (Local.BaseRing c) Q] [Module.Injective (Local.BaseRing c) Q]

def originalActualClosedSideFromSamePPhysicalResult85
    (hilb : MOV.Hilbert
      (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K))) :
    let j₀ := P.originalActualPulledStructureInclusion81 Kar
    let p₀ := P.originalActualPulledStructureProjection81 hc Kar
    let sp := P.originalActualPulledStructureSplit81 hc Kar
    let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
    letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
    letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
    letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
    let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar cut
    letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
      nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
        (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
    ∀ (ra : Result c M₀) (ma : McKayClass K A₀)
      (mckT : Restriction.McKay (P.originalSixKarMarkOnCompletedSheaf81 hc Kar))
      (b : MarkedComparison (P.originalActualPublishedCompletedStableSymbols81 hc Kar D) A₀
        (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K)))
      (serre : Height.Serre (HigherReconstruction.D5Contact.Formal.S K)),
    let nf := P.originalActualPublishedMarkedComplementNoFree81 hc Kar D mckT
    letI : Module.Finite (Local.BaseRing c) M₀ := ra.1
    letI : Nontrivial M₀ := by
      rcases subsingleton_or_nontrivial M₀ with h|h
      · exact (ra.2.1 (Module.Free.of_subsingleton _ _)).elim
      · exact h
    letI : Nontrivial ((Standard.C (Local.BaseRing c) M₀).A K) := Standard.nonzero K nf
    letI : IsDomain (Local.BaseRing c) := (Local.normal_of_serre c serre).1
    letI : Module.Finite (Local.BaseRing c) (FreeComponent.Column (Local.BaseRing c) M₀) :=
      ExactImage.finiteColumn (Local.BaseRing c) M₀
    ∀ (sa : BoothSite E M₀ Perf m)
      (pa : sa.Nonpositive 3)
      (oa : PeifferBar.Adjoined.Modifying.OneCurve.Four.Models.Classification E sa.sg sa.Γ)
      (_transfer : NCCR.Transfer (presentation ((Standard.C (Local.BaseRing c) M₀).data K)))
      (_bcl : actualSamePPhysicalBCLRestriction85 ((Standard.C (Local.BaseRing c) M₀).data K))
      (_hull : Matlis.Seed K (maximalIdeal (Local.BaseRing c)) Q)
      (_iw : NCCR.RightMatlisCY (Local.BaseRing c) K (Module.End (Local.BaseRing c) ((Local.BaseRing c)×M₀)) Q)
      (_ar : b.U.arInput b.φ) (_ld : Model.dualityInput b.φ)
      (_read : ownBoothCanonicalRegularAction85 sa),
    let p := HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.presented (0:K)
    let ord : Order K (Local.BaseRing c) M₀ :=
      originalActualOrderFromOwnPhysicalResult85 b p ra ma nf serre
    let r := actualOwnBoothAtColumn85 ord sa pa oa
    ∀ (o : HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel.Orlov (Reduction.equation c) r.sg r.Γ)
      (_natural : o.Natural r.image b.U.mf),
      ActualClosedSide85 b p hilb :=
  let j₀ := P.originalActualPulledStructureInclusion81 Kar
  let p₀ := P.originalActualPulledStructureProjection81 hc Kar
  let sp := P.originalActualPulledStructureSplit81 hc Kar
  let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar cut
  letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
      (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
  fun ra ma mckT b serre =>
    let nf := P.originalActualPublishedMarkedComplementNoFree81 hc Kar D mckT
    letI : Module.Finite (Local.BaseRing c) M₀ := ra.1
    letI : Nontrivial M₀ := by
      rcases subsingleton_or_nontrivial M₀ with h|h
      · exact (ra.2.1 (Module.Free.of_subsingleton _ _)).elim
      · exact h
    letI : Nontrivial ((Standard.C (Local.BaseRing c) M₀).A K) := Standard.nonzero K nf
    letI : IsDomain (Local.BaseRing c) := (Local.normal_of_serre c serre).1
    letI : Module.Finite (Local.BaseRing c) (FreeComponent.Column (Local.BaseRing c) M₀) :=
      ExactImage.finiteColumn (Local.BaseRing c) M₀
    fun sa pa oa transfer bcl hull iw ar ld read =>
      fun o natural =>
        originalActualClosedSideFromOwnResultAndCommonZero85 b hilb ra ma nf serre
          sa pa oa transfer bcl Q hull iw ar ld read o natural

#print axioms originalActualClosedSideFromSamePPhysicalResult85
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
