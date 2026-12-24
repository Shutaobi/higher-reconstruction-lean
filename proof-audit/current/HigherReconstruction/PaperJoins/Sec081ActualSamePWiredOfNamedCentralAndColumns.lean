import HigherReconstruction.PaperJoins.Sec081ActualPublishedOwnTimeCentralAndNamedAtlasColumns
import HigherReconstruction.HDCarry

/-! Direct actual physical Wiring from the verified own Time.Central,
same marked Time.Atlas, and its literal reduced columns. All ambient
types and maps of Reduction.wires are explicitly those of the same
original Cech model; no heavy inference of a raw dependent carrier,
unrelated model, or replacement scalar instance. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.FiniteQuotient HigherReconstruction.FiniteQuotient.Standard
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open HigherReconstruction.D5Contact.Formal.Geometry.Moment
open HigherReconstruction.D5Contact.Formal.GenericDoubleRoot
open HigherReconstruction.D5Contact.Formal.Singular
open Moment.Transfer Moment.Transfer.GeometryMap Moment.Transfer.GeometryMap.Reduction
universe u
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] Fibre.MF.scalars local_ring noeth HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk.Ordered.scalars
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
variable (hc : P.oldToCompleted.IsCanonicalPullbackUnit) (Kar : NativeActualOriginalKarMarkedChoice U)
variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)
variable (fT : ∀ a,NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T Vt)
local notation "R₀" => Local.BaseRing c
local notation "aP" => nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
local notation "aC" => nativeD5PublishedCentralGamma K c i hi
local notation "O" => nativeD5PublishedCompletedOrderedAtlas K c i hi
local notation "C₀" => NativeActualCechEndSlot O T
local notation "j₀" => P.originalActualPulledStructureInclusion81 Kar
local notation "p₀" => P.originalActualPulledStructureProjection81 hc Kar
local notation "sp" => P.originalActualPulledStructureSplit81 hc Kar
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp


local notation "A₀" => P.originalActualPublishedReducedKarSections81 hc Kar cut

abbrev actualSamePAmbientModel81 :=
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  Model c M₀

abbrev actualSamePAmbientCut81
    (Umodel : P.actualSamePAmbientModel81 hc Kar) :=
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  Umodel.actualCut

abbrev actualSamePWiredOutcome81
    (Umodel : P.actualSamePAmbientModel81 hc Kar)
    (q : P.actualSamePAmbientCut81 hc Kar Umodel) :=
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule aC (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
  Wired (P.originalActualPublishedCompletedStableSymbols81 hc Kar D) Umodel q A₀

theorem originalActualSamePWiredOfNamedCentralAndColumns81
    (aug : actualPublishedAugmentationOwnAtlas81 fT)
    (columns : P.originalActualPublishedOwnOnColumns81 hc Kar fT cut)
    (Umodel : P.actualSamePAmbientModel81 hc Kar)
    (q : P.actualSamePAmbientCut81 hc Kar Umodel) :
    P.actualSamePWiredOutcome81 hc Kar D cut Umodel q := by
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  letI := nativeActualGlobalEndBaseAlgebra aP T
  letI : ∀ s,Algebra R₀ (C₀ s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra aP (nativeAtlasFiniteIntersection O s) T
  letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule aC (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
  let B₀ := P.originalActualPublishedCompletedTimeAtlas81 hc Kar D
  let i₀ := nativeActualCechOriginalAugmentation T O aP
  let ed := ((nativeD5PublishedCompletedCechFaces K c i hi T fT).nonemptyRestrictions aP).asStrict.edges
  have hCentral : Time.Central (Local.time c) i₀.toLinearMap (delta ed 0)
      (fun n => delta ed (n+1)) := actualPublishedCentralOwnAtlas81 fT aug
  have hColumns : OnColumns (c:=c) (delta ed 0) (fun j => i₀ (B₀.v j)) A₀ :=
    P.originalActualPublishedOwnColumnsOnNamedAtlas81 hc Kar D fT cut columns
  exact wires (K:=K) (c:=c) (M:=M₀) (A:=A₀)
    (Γ:=End T) (P:=Slots C₀ 0) (N:=fun n : ℕ => Slots C₀ (n+1))
    (s:=P.originalActualPublishedCompletedStableSymbols81 hc Kar D)
    (i:=i₀) (d₀:=delta ed 0) (d:=fun n=>delta ed (n+1)) Umodel q B₀
    hCentral (fun j => P.originalActualPublishedCompletedStableSymbols_vertex81 hc Kar D j) hColumns

#print axioms originalActualSamePWiredOfNamedCentralAndColumns81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
