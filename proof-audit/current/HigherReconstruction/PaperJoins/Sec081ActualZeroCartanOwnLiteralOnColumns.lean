import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanBasicAndFivePhysicalColumns
import HigherReconstruction.PaperJoins.Sec081ActualRankOneEndFixedColumnsAndClassificationLabels
import HigherReconstruction.PaperJoins.Sec081OriginalTimeCutReadsAllOldKarArrows
import D5ActualPublishedCompletedOnColumnsActualCentral

/-! Apply the already constructed basic and central classification to the
literal reduced summands of the SAME actual completed marked contraction.
A_i is precisely Γ(equalizer(red(e_i),id)) required by OnColumns. No
chosen frame, separate depth assumption or new mark is supplied. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open Moment Moment.Transfer Extending Moment.Transfer.GeometryMap.Reduction
open FiniteQuotient.Standard Fibre.McKay Summands
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] centralAlg
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable [IsLocalRing (centralRing K)]
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (f₀ : ∀ a,NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (ft : ∀ a,NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
variable (fT : ∀ a,NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (Kar : NativeActualOriginalKarMarkedChoice U)
local notation "Y" => publishedCompletedCentralSurface K c i hi
local notation "Rloc" => centralRing K
local notation "a" => nativeD5PublishedCentralGamma K c i hi
local notation "α" => nativeD5PublishedCompletedGammaForTimeCut K c i hi
local notation "V₅" => _root_.HigherReconstruction.D5Contact.Formal.Geometry.Moment.V

include ft fT in
theorem originalActualZeroCartanClassifiesOwnLiteralTimeCutSummandsAndOnColumns81
    (e : letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
      letI := nativeActualGlobalEndBaseAlgebra a V₀
      Rloc⊗[Ambient K]End U≃ₐ[Rloc]End V₀)
    (eReads : letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
      letI := nativeActualGlobalEndBaseAlgebra a V₀
      ∀ x : End U,e ((1:Rloc)⊗ₜ[Ambient K]x)=P.actualCentralOrigZeroEndHom f₀ x)
    {N : Type u} [AddCommGroup N] [Module Rloc N] [Module.IsReflexive Rloc N]
    (l : N→ₗ[Rloc]Rloc) (v : N) (lv : l v=1)
    (φ : letI := nativeActualGlobalEndBaseAlgebra a V₀; End V₀≃ₐ[Rloc](Module.End Rloc N)ᵐᵒᵖ)
    (free : φ (P.actualCentralOrigZeroMark f₀ Kar.unit Kar.projection)=MulOpposite.op (originalMarkedRankOneOp81 l v))
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra a V₀; Module.Finite Rloc (End V₀))
    (S : V₅→Type u) [∀ j,AddCommGroup (S j)] [∀ j,Module Rloc (S j)] (std : Classification Rloc S)
    (χ : letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V₀
      ClosedFibreVertex22→(originalZeroCartanSheafPhysicalFibre81 K c i hi V₀)→ₐ[K]K)
    (labels : ∀ j k,χ j (P.originalZeroCartanFixedKarMarkAtKappa81 Kar f₀ k)=if k=j then 1 else 0)
    (nil : ∀ d,(∀ j,χ j d=0)→IsNilpotent d)
    (hc : P.oldToCompleted.IsCanonicalPullbackUnit) (ht : P.completedToCentral.IsCanonicalPullbackUnit)
    (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T Vt)
    (aff : ∀ s : Finset (Fin 6),s.Nonempty→P.completedToCentral.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (read : NativeD5PublishedCentralCutReadsOriginal K c i hi fT P.completedToCentral aff cut)
    (oldAug :
      let O := nativeD5PublishedCompletedOrderedAtlas K c i hi
      let C := NativeActualCechEndSlot O T
      letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
      letI : ∀ s, Algebra (Local.BaseRing c) (C s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection O s) T
      let ed := ((nativeD5PublishedCompletedCechFaces K c i hi T fT).nonemptyRestrictions α).asStrict.edges
      Augmented (nativeActualCechOriginalAugmentation T O α).toLinearMap (delta ed 0)
        (fun n => delta ed (n+1)))
    (regular :
      let O := nativeD5PublishedCompletedOrderedAtlas K c i hi
      let C := NativeActualCechEndSlot O T
      letI : ∀ s, Module (Local.BaseRing c) (C s) := fun s =>
        (nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection O s) T).toModule
      Time.Regular (timeMap c).t (Slots C 1) ∧ Time.Regular (timeMap c).t (Slots C 2)) :
    letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
    letI := nativeActualOldCartanEndAlgebra U
    letI := nativeActualGlobalEndBaseAlgebra α T
    letI := nativeActualGlobalEndBaseAlgebra a Vt
    let O := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let C := NativeActualCechEndSlot O T
    letI : ∀ s, Algebra (Local.BaseRing c) (C s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection O s) T
    let edges := ((nativeD5PublishedCompletedCechFaces K c i hi T fT).nonemptyRestrictions α).asStrict.edges
    let Aug := nativeActualCechOriginalAugmentation T O α
    let v := P.originalSixKarMarkOnCompletedSheaf81 hc Kar
    let Q := fun j : V₅ => nativeD5PublishedCentralReducedMarkedSummand K c i hi cut (v (some j))
      (P.originalSixKarMarkOnCompletedSheaf_idem81 hc Kar (some j)).eq
    let A : V₅→Type u := fun j => NativeActualGlobalSections (Q j).summand
    letI : ∀ j, Module Rloc (A j) := fun j => nativeActualGlobalSectionBaseModule a (Q j).summand
    Basic (fun j => (1:Rloc)⊗ₜ[Ambient K]Kar.actualOrdinaryDiagram.E j) ∧ Classification Rloc A ∧
      OnColumns (c:=c) (delta edges 0) (fun j => Aug (v j)) A := by
  letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
  letI := nativeActualOldCartanEndAlgebra U
  letI := nativeActualGlobalEndBaseAlgebra a V₀
  letI := nativeActualGlobalEndBaseAlgebra a Vt
  letI := nativeActualGlobalEndBaseAlgebra α T
  letI := nativeActualGlobalSectionBaseModule a V₀
  letI := nativeActualGlobalSectionBaseModule a Vt
  letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V₀
  let H := Kar.actualOrdinaryDiagram
  let ES (j : ClosedFibreVertex22) := P.actualCentralOrigZeroEndHom f₀ (H.E j)
  let ET := P.originalSixKarMarkOnCompletedSheaf81 hc Kar
  let m (j : ClosedFibreVertex22) : ET j*ET j=ET j :=
    (P.originalSixKarMarkOnCompletedSheaf_idem81 hc Kar j).eq
  let Q (j : V₅) := nativeD5PublishedCentralReducedMarkedSummand K c i hi cut (ET (some j)) (m (some j))
  let A (j : V₅) := NativeActualGlobalSections (Q j).summand
  letI : ∀ j,Module Rloc (A j) := fun j => nativeActualGlobalSectionBaseModule a (Q j).summand
  obtain ⟨bOld,classification⟩ := P.originalActualZeroCartanBasicAndFiveClassifiedPhysicalColumns81
    f₀ Kar e eReads l v lv φ free finiteEnd S std χ labels nil
  have rd (j : ClosedFibreVertex22) : cut.red (ET j)=P.actualCentralTimeEndHom ft (H.E j) :=
    P.originalLiteralTCutReadsEveryOldArrow81 fT ft aff hc ht cut read (H.E j)
  let Z := P.actualCentralEndAlgEquiv f₀ ft
  have rdZ (j : ClosedFibreVertex22) : Z (ES j)=cut.red (ET j) :=
    (P.actualCentralEndAlgEquiv_reads_all_oldEnd f₀ ft (H.E j)).trans (rd j).symm
  let η₀ := nativeD5WholeCentralUnitViaOriginalZero K c i hi P.oldZero P.zeroToCentral
  let j0 := η₀.pulledUnitInclusion Kar.unit
  obtain ⟨p0,s0,m0⟩ := P.originalZeroCartanActualFreeSplitReadsSameMark81 f₀ Kar
  have mf0 : φ (End.of (p0≫j0))=MulOpposite.op (originalMarkedRankOneOp81 l v) :=
    (congrArg φ m0).trans free
  obtain ⟨ℓ,unit,hq,mq,_⟩ := originalActualGammaNaturalRankOneAndFiniteFromSameMarkedOpposite81
    a j0 p0 s0 l v lv φ mf0 finiteEnd
  let qΓ := AlgEquiv.ofBijective (nativeActualGlobalEndPush a V₀) hq
  have read0 : ES none=End.of (p0≫j0) := by
    change P.actualCentralOrigZeroEndHom f₀ (H.E none)=_
    rw [Kar.actualOrdinaryDiagram_reads_free]
    exact (η₀.originalEndThroughActualCoverHom_mark
      P.asCechComparison.same P.asCechComparison.first (nativeD5PublishedCentralCechFaces K c i hi V₀ f₀)
      a (nativeD5PublishedCentralOrderedAtlas_cover K c i hi) (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ f₀)
      Kar.unit Kar.projection).trans m0.symm
  have rank0 : qΓ (ES none)=originalMarkedRankOneOp81 ℓ (originalFreeUnitVector81 j0) :=
    (congrArg qΓ read0).trans mq
  have idem0 (j : ClosedFibreVertex22) : ES j*ES j=ES j := by
    apply Z.injective
    rw [map_mul,rdZ,←map_mul,m]
  let O := nativeD5PublishedCentralOrderedAtlas K c i hi
  let idx (s : Intersection 6 0) : Fin 6 := (Finset.card_eq_one.mp s.property).choose
  have sing (s : Intersection 6 0) : s=nativeActualCechZeroSlot (idx s) :=
    Subtype.ext (Finset.card_eq_one.mp s.property).choose_spec
  let AR (s : Intersection 6 0) := nativeD5PublishedCentralChartObject K c i hi (idx s)
  let κ (s : Intersection 6 0) : Spec (AR s)⟶Y := nativeD5PublishedCentralChartIncl K c i hi (idx s)
  letI : ∀ s,IsOpenImmersion (κ s) := fun s => nativeD5PublishedCentralChartIncl_open K c i hi (idx s)
  have ropen (s : Intersection 6 0) : nativeActualCechZeroOpen O s=(κ s).opensRange :=
    (congrArg (nativeActualCechZeroOpen O) (sing s)).trans (nativeActualCechZeroOpen_mk O (idx s))
  let ηt := nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral
  let jt := ηt.pulledUnitInclusion Kar.unit
  obtain ⟨pt,st,mt⟩ := actualPulledOriginalMark_has_global_split ηt P.asCechComparison.same
    P.asCechComparison.second (nativeD5PublishedCentralCechFaces K c i hi Vt ft) a
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi) (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft)
    κ ropen (fun s => ft (idx s)) Kar.unit Kar.projection Kar.isSplit
  have readt : cut.red (ET none)=End.of (pt≫jt) :=
    (rd none).trans ((Kar.actualCentralTimeDiagram_reads_free P ft).trans mt.symm)
  have own (j : V₅) : LinearMap.range (nativeActualGlobalEndPush a V₀ (ES (some j))) ≃ₗ[Rloc] A j := by
    let E := originalActualFixedColumnToOwnPhysicalRange81 qΓ (ES (some j)) (ES none)
      (idem0 (some j)) ℓ (originalFreeUnitVector81 j0) unit rank0
    let J := originalActualFixedColumnAlongSameAlgEquiv81 Z (ES (some j)) (ES none)
    let F := nativeD5PublishedCentralReducedMarkedColumnEquiv K c i hi cut (ET (some j)) (ET none)
      (m (some j)) jt pt st readt
    have eJ : fixed (R:=Rloc) (ES (some j)) (ES none) ≃ₗ[Rloc]
        fixed (R:=Rloc) (cut.red (ET (some j))) (cut.red (ET none)) := by
      rw [←rdZ,←rdZ]
      exact J
    exact E.symm.trans (eJ.trans F)
  have classA := originalActualClassificationAlongSameMarkedColumns81 own classification
  have on := nativeD5PublishedCompleted_onColumns_actualCentralSections K c i hi fT cut ET m
    jt pt st readt oldAug regular
  exact ⟨bOld,classA,on⟩

#print axioms originalActualZeroCartanClassifiesOwnLiteralTimeCutSummandsAndOnColumns81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
