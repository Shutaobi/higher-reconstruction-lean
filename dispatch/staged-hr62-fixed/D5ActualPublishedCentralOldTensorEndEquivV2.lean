import D5ActualPublishedCentralCutFromNative
import D5ActualPointedSameTimeTarget
import D5ActualIndependentOldChosenBundleCompletedPointing

/-! The actual old End uses the original Wire scalars; the genuine
published central End uses the same t-cut. Their equivalence records
exactly the old morphism that produces every marked projector. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut HROriginalKMIndependentOldRawAtlas
open HROriginalKMArcManuscriptCoordinates ChartLift Moment.Transfer.GeometryMap.Reduction
open scoped TensorProduct
universe u
attribute [local instance] centralAlg
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {U : (independentOldRawScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}

abbrev nativeD5IndependentOldAmbientEndAlgebraForTime
    (U : (independentOldRawScheme K).Modules) (i : K) : Algebra (Ambient K) (End U) :=
  originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U

abbrev NativeD5IndependentOldPointedForPublished
    (ins : End U →+* End (nativeD5PublishedBundleAsNative K c i hi T)) :=
  letI : Algebra (Ambient K) (End U) := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
  letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
    nativeD5CompletedNativeEndAlgebra K c i hi T
  ChartLift.Pointed (Ambient K) (timeMap c) ins

variable {ins : End U →+* End (nativeD5PublishedBundleAsNative K c i hi T)}
variable (p : NativeD5IndependentOldPointedForPublished K c i hi ins)
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')

def nativeD5PublishedCentralOldTensorEndEquiv :
    letI : Algebra (Ambient K) (End U) := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
    letI : Algebra (centralRing K) (End T') :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
    (centralRing K ⊗[Ambient K] End U) ≃ₐ[centralRing K] End T' := by
  letI : Algebra (Ambient K) (End U) := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
  letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
    nativeD5CompletedNativeEndAlgebra K c i hi T
  letI : Algebra (centralRing K) (End T') :=
    nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
  exact ChartLift.Pointed.compareCentralTarget p (nativeD5PublishedCentralCutFromNative K c i hi cut)

theorem nativeD5PublishedCentralOldTensorEndEquiv_reads (x : End U) :
    letI : Algebra (Ambient K) (End U) := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
    letI : Algebra (Local.BaseRing c) (End T) :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
    letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
      nativeD5CompletedNativeEndAlgebra K c i hi T
    letI : Algebra (centralRing K) (End T') :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
    nativeD5PublishedCentralOldTensorEndEquiv K c i hi p cut ((1 : centralRing K) ⊗ₜ[Ambient K] x) =
      cut.red ((nativeD5PublishedEndAsNativeAlgEquiv K c i hi T).symm (ins x)) := by
  letI : Algebra (Ambient K) (End U) := nativeD5IndependentOldAmbientEndAlgebraForTime K U i
  letI : Algebra (Local.BaseRing c) (End T) :=
    nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
  letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
    nativeD5CompletedNativeEndAlgebra K c i hi T
  letI : Algebra (centralRing K) (End T') :=
    nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
  exact ChartLift.Pointed.compareCentralTarget_original p (nativeD5PublishedCentralCutFromNative K c i hi cut) x

#print axioms nativeD5PublishedCentralOldTensorEndEquiv
#print axioms nativeD5PublishedCentralOldTensorEndEquiv_reads
end HigherReconstruction.D5ActualAffine
end
