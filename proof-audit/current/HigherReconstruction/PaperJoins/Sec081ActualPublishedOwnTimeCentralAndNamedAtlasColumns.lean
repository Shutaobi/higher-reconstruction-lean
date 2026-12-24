import HigherReconstruction.PaperJoins.Sec081ActualPublishedOriginalTimeAtlasFromSameKarMarkDuality
import D5ActualPublishedCompletedOnColumnsActualCentral
import D5ActualPublishedCompletedTimeOnCech
import HigherReconstruction.HDCarry

/-! Wire the literal actual Γ(p) complement of the published original
completed contraction. The positive-degree time regularity is computed on EVERY actual
Cech cochain by the named complete chart scalar argument; this
supplies Time.Central by its theorem.
The OnColumns input concerns the actual canonical reduced summands
of the original time-cut, not chosen replacement modules. -/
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
local notation "a" => nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
local notation "b" => nativeD5PublishedCentralGamma K c i hi
local notation "O" => nativeD5PublishedCompletedOrderedAtlas K c i hi
local notation "C₀" => NativeActualCechEndSlot O T
local notation "j₀" => P.originalActualPulledStructureInclusion81 Kar
local notation "p₀" => P.originalActualPulledStructureProjection81 hc Kar
local notation "sp" => P.originalActualPulledStructureSplit81 hc Kar
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp

/-- The actual quotient action on the complement, including the literal
quotient's own scalar action on the base ring. Use the quotient presentation
rather than changing this action to an independently synthesized Algebra.smul. -/
private theorem actualQuotientCompHomTower81 {B : Type u} [CommRing B] (J : Ideal B)
    {N : Type u} [AddCommGroup N] [Module (B ⧸ J) N] :
    letI : Module B N := Module.compHom N (Ideal.Quotient.mk J)
    IsScalarTower B (B ⧸ J) N := by
  letI : Module B N := Module.compHom N (Ideal.Quotient.mk J)
  constructor
  intro bb rr nn
  obtain ⟨yy,rfl⟩ := Ideal.Quotient.mk_surjective rr
  change (Ideal.Quotient.mk J (bb * yy)) • nn =
    (Ideal.Quotient.mk J bb) • ((Ideal.Quotient.mk J yy) • nn)
  rw [map_mul, mul_smul]

/-- The module scalars of this specific complement are the literal
completed hypersurface quotient scalars. -/
def originalActualPublishedAmbientComplementModule81 :
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    Module (HigherReconstruction.D5Contact.Formal.S K) M₀ :=
  Module.compHom M₀ (Ideal.Quotient.mk (Local.equation c))

theorem originalActualPublishedAmbientComplementTower81 :
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
    IsScalarTower (HigherReconstruction.D5Contact.Formal.S K) R₀ M₀ :=
  actualQuotientCompHomTower81 (Local.equation c) (N:=M₀)

def originalActualPublishedReducedKarSummand81 (j : Moment.V) :=
  nativeD5PublishedCentralReducedMarkedSummand K c i hi cut
    (P.originalSixKarMarkOnCompletedSheaf81 hc Kar (some j))
    (P.originalSixKarMarkOnCompletedSheaf_idem81 hc Kar (some j)).eq

abbrev originalActualPublishedReducedKarSections81 (j : Moment.V) : Type u :=
  NativeActualGlobalSections (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
local notation "A₀" => P.originalActualPublishedReducedKarSections81 hc Kar cut

/-- Keep each exact dependent geometric input in a named, reducible type:
the large final declaration need not re-elaborate the same complement and
Čech instances in every argument. No caller can choose a different carrier. -/
abbrev actualPublishedAugmentationOwnAtlas81 :=
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s,Algebra R₀ (C₀ s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection O s) T
  let ed := ((nativeD5PublishedCompletedCechFaces K c i hi T fT).nonemptyRestrictions a).asStrict.edges
  Augmented (nativeActualCechOriginalAugmentation T O a).toLinearMap
    (delta ed 0) (fun n => delta ed (n+1))

abbrev originalActualPublishedOwnOnColumns81 :=
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s,Algebra R₀ (C₀ s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection O s) T
  letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule b (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
  let ed := ((nativeD5PublishedCompletedCechFaces K c i hi T fT).nonemptyRestrictions a).asStrict.edges
  OnColumns (c:=c) (delta ed 0)
    (fun j => nativeActualCechOriginalAugmentation T O a (P.originalSixKarMarkOnCompletedSheaf81 hc Kar j)) A₀

/-- The actual time-regularity theorem applies to every original Cech
slot, hence the original augmentation has the precise Time.Central
condition, independently of any factorization model. -/
theorem actualPublishedCentralOwnAtlas81 (aug : actualPublishedAugmentationOwnAtlas81 fT) :
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI : ∀ s,Algebra R₀ (C₀ s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection O s) T
    let i₀ := nativeActualCechOriginalAugmentation T O a
    let ed := ((nativeD5PublishedCompletedCechFaces K c i hi T fT).nonemptyRestrictions a).asStrict.edges
    Time.Central (Local.time c) i₀.toLinearMap (delta ed 0) (fun n => delta ed (n+1)) := by
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s,Algebra R₀ (C₀ s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection O s) T
  let i₀ := nativeActualCechOriginalAugmentation T O a
  let ed := ((nativeD5PublishedCompletedCechFaces K c i hi T fT).nonemptyRestrictions a).asStrict.edges
  have regAll (n : ℕ) : Time.Regular (Local.time c) (Slots C₀ (n+1)) :=
    nativeD5PublishedCompletedTime_regularInSameSlots K c i hi T fT (n+1)
  exact Time.central (show Augmented i₀.toLinearMap (delta ed 0)
    (fun n => delta ed (n+1)) from aug) regAll

/-- The exact own physical columns obtained from the original Kar marks
are precisely the columns of the already verified named Time.Atlas.
This identifies the inputs of the existing general wires theorem without
introducing a factorization or replacing any surface module. -/
theorem originalActualPublishedOwnColumnsOnNamedAtlas81
    (columns : P.originalActualPublishedOwnOnColumns81 hc Kar fT cut) :
    letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI : ∀ s,Algebra R₀ (C₀ s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection O s) T
    letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
      nativeActualGlobalSectionBaseModule b (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
    let B := P.originalActualPublishedCompletedTimeAtlas81 hc Kar D
    let i₀ := nativeActualCechOriginalAugmentation T O a
    let ed := ((nativeD5PublishedCompletedCechFaces K c i hi T fT).nonemptyRestrictions a).asStrict.edges
    OnColumns (c:=c) (delta ed 0) (fun j => i₀ (B.v j)) A₀ := by
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s,Algebra R₀ (C₀ s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection O s) T
  letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule b (P.originalActualPublishedReducedKarSummand81 hc Kar cut j).summand
  let B := P.originalActualPublishedCompletedTimeAtlas81 hc Kar D
  let i₀ := nativeActualCechOriginalAugmentation T O a
  let ed := ((nativeD5PublishedCompletedCechFaces K c i hi T fT).nonemptyRestrictions a).asStrict.edges
  change OnColumns (c:=c) (delta ed 0)
    (fun j => i₀ (P.originalSixKarMarkOnCompletedSheaf81 hc Kar j)) A₀
  exact columns

#print axioms originalActualPublishedAmbientComplementTower81
#print axioms actualPublishedCentralOwnAtlas81
#print axioms originalActualPublishedOwnColumnsOnNamedAtlas81
end HigherReconstruction.D5ActualAffine.NativeD5WholeCentralSameOriginalUnits
end
