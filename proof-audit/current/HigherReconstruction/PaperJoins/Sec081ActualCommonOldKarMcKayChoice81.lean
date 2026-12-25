import HigherReconstruction.PaperJoins.Sec081ActualNamedPullbacksAtOwnU81
import HigherReconstruction.PaperJoins.Sec081ActualDerivedQCSubcategory81
import HigherReconstruction.PaperJoins.Sec081NativeOwnUCentralGDInputsForCor85

/-! One common old choice in the complex paper. Kar19 §4.3 and
Theorem 3.3/Prop4.15 choose the actual marked old vector bundle together
with the genuine VdB tilting property, on the usual derived category.
VdB 3.2.5, 3.2.8, 3.2.11 and Stacks 0FDC/09IS/0A9B supply the
actual unbounded-generator interpretation. This is a *named standard
existence input*, not an inference from arbitrary End-presenting U.
The separately named finite affine Cech comparison is indexed by this
exact U and old category. Its actual zero-Cartan pullback, chosen
once before c,d, is shared by all parameter-dependent pulls. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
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
universe u v w
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] centralAlg local_ring HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth Disk.Ordered.scalars Fibre.MF.scalars central_local
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue

variable (K : Type u) [Field K] [CharZero K]

structure NativeActualCommonOldKarChoice81 where
  DOldActual : Type v
  [oldActualCat : Category.{w} DOldActual]
  R₀ : NativeActualSchemeDerivedQCRead81 (independentOldRawScheme K) DOldActual
  U : (independentOldRawScheme K).Modules
  old : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens)
  Kar : NativeActualOriginalKarMarkedChoice U
  tilts : Tilts R₀.shift (R₀.degree.obj ⟨U,nativeActualAffineQC_of_pointwiseSplit old⟩)

/-- Named actual old Kar/VdB realization. The original paper uses K=ℂ;
this definition does not claim it for every field K. -/
def NativeNamedKarOldChoiceExistence81 : Prop :=
  Nonempty (NativeActualCommonOldKarChoice81.{u,v,w} K)

namespace NativeActualCommonOldKarChoice81
variable {K}
variable (O : NativeActualCommonOldKarChoice81.{u,v,w} K)

def OldCechRead81 : Type _ := by
  letI := O.oldActualCat
  exact ∀ point : ∀ a,NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K O.U)
      (nativeD5OriginalSixOrderedAtlas K a),
    let P₀ := nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K O.U) point
    let O₀ := nativeD5OriginalSixOrderedAtlas K
    let a₀ := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
    letI : ∀ s,Algebra (OriginalParameters K)
        (NativeActualCechEndSlot O₀ (nativeD5IndependentOldTransportedBundle K O.U) s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a₀ (nativeAtlasFiniteIntersection O₀ s) (nativeD5IndependentOldTransportedBundle K O.U)
    let r₀ := (P₀.nonemptyRestrictions a₀).asStrict.edges
    ∀ n : ℕ, (O.R₀.degree.obj ⟨O.U,nativeActualAffineQC_of_pointwiseSplit O.old⟩ ⟶
      (O.R₀.shift ((n:ℤ)+1)).obj (O.R₀.degree.obj ⟨O.U,nativeActualAffineQC_of_pointwiseSplit O.old⟩)) ≃
      positive (delta r₀ 0) (fun k => delta r₀ (k+1)) n

def oldZero (H : NativeActualPullbackExistence81.{u}) :
    NativeActualOldZeroPullback81 K O.U :=
  nativeActualChooseOldZero81 K O.U H

def pullsAt (H : NativeActualPullbackExistence81.{u})
    (L : NativeActualAffinePullbackRead81.{u})
    (Awin : NativeActualStacks01SDAffineBaseChange.{u})
    (Aframes : NativeActualStacks03DOPullbackFrames81.{u})
    (c i : K) (hi : i^2 = -1) :
    NativeOwnUPullbacksForCor85 c i hi (O.oldZero H).η₀ :=
  nativeOwnUPullbacksFromNamed81 c i hi (O.oldZero H).η₀ H L Awin Aframes
    O.old (O.oldZero H).hcZero

#print axioms pullsAt
end NativeActualCommonOldKarChoice81

/-- Ordinary complete central D5 McKay/Krull-Schmidt reference choices,
independent of c. The actual original mark and its physical columns are
identified by existing same-P theorems, never assumed in this record. -/
structure NativeActualCommonCentralMcKayRef81 [IsLocalRing (centralRing K)] where
  Sref : Moment.V→Type u
  [addSref : ∀ j,AddCommGroup (Sref j)]
  [modSref : ∀ j,Module (centralRing K) (Sref j)]
  std : Classification (centralRing K) Sref

def NativeNamedCommonCentralMcKayExistence81 [IsLocalRing (centralRing K)] : Prop :=
  Nonempty (NativeActualCommonCentralMcKayRef81 K)

end HigherReconstruction.D5ActualAffine
end
