import D5ActualPublishedEndAsNativeAlgEquiv
import D5ActualMarkedSpecializationSourceAlgEquiv
import D5ActualPublishedCentralReducedMarkedColumn

/-! The genuine published central reduction, on the *same* native
completed End carrier as the original marked tensor reduction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}

def nativeD5PublishedCentralCutFromNative
    (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T') :
    letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
      nativeD5CompletedNativeEndAlgebra K c i hi T
    letI : Algebra (centralRing K) (End T') :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
    Time.MarkedSpecialization
      (Γ := End (nativeD5PublishedBundleAsNative K c i hi T)) (Δ := End T') (timeMap c) := by
  letI : Algebra (Local.BaseRing c) (End T) :=
    nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
  letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
    nativeD5CompletedNativeEndAlgebra K c i hi T
  letI : Algebra (centralRing K) (End T') :=
    nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
  exact cut.precomposeSource (nativeD5PublishedEndAsNativeAlgEquiv K c i hi T).symm

theorem nativeD5PublishedCentralCutFromNative_red
    (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')
    (x : End (nativeD5PublishedBundleAsNative K c i hi T)) :
    letI : Algebra (Local.BaseRing c) (End T) :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
    letI : Algebra (Local.BaseRing c) (End (nativeD5PublishedBundleAsNative K c i hi T)) :=
      nativeD5CompletedNativeEndAlgebra K c i hi T
    letI : Algebra (centralRing K) (End T') :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
    (nativeD5PublishedCentralCutFromNative K c i hi cut).red x =
      cut.red ((nativeD5PublishedEndAsNativeAlgEquiv K c i hi T).symm x) := rfl

#print axioms nativeD5PublishedCentralCutFromNative
#print axioms nativeD5PublishedCentralCutFromNative_red
end HigherReconstruction.D5ActualAffine
end
