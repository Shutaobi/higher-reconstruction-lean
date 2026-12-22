import D5ActualPublishedCompletedAppTopIso
import D5ActualPublishedCentralReducedMarkedColumn
import D5ActualOriginalFreeDiagonalColumn

/-! Scalar global sections of the actual whole t=0 surface, using
only the already established completed scalar isomorphism, the exact
same marked time cut, and its original split-unit read.  Neither an
independent Hartogs argument on the central surface nor an identification
of an auxiliary bundle enters this step. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {T' : (publishedCompletedCentralSurface K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
  (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
  (split : j ≫ p = 𝟙 _)
variable (j' : nativeStructureModule (publishedCompletedCentralSurface K c i hi) ⟶ T')
  (p' : T' ⟶ nativeStructureModule (publishedCompletedCentralSurface K c i hi))
  (split' : j' ≫ p' = 𝟙 _)
variable (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T T')

include split split' in
theorem nativeD5PublishedCentralGamma_bijective_of_freeRead
    (readFree :
      letI : Algebra (Local.BaseRing c) (End T) :=
        nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
      letI : Algebra (centralRing K) (End T') :=
        nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) T'
      cut.red (End.of (p ≫ j)) = End.of (p' ≫ j')) :
    Function.Bijective (nativeD5PublishedCentralGamma K c i hi) := by
  let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  let β := nativeD5PublishedCentralGamma K c i hi
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra α T
  letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
  let e : End T := End.of (p ≫ j)
  have he : e * e = e := nativeActualOriginalFreeMark_idempotent j p split
  have he' : cut.red e * cut.red e = cut.red e := by rw [← map_mul, he]
  have hOld : Function.Bijective α := by
    let E := nativeD5PublishedCompletedScalarGamma_ringEquiv K c i hi
    have h : (fun r : Local.BaseRing c => E r) = α :=
      funext (nativeD5PublishedCompletedScalarGamma_ringEquiv_reads K c i hi)
    exact h ▸ E.bijective
  have freeOld : Function.Bijective (fun r : Local.BaseRing c => r •
      Time.fixedDiagonalUnit (R := Local.BaseRing c) e he) :=
    (nativeActualOriginalFreeMark_freeness_iff α j p split e rfl he).mpr hOld
  have freeNew : Function.Bijective (fun s : centralRing K => s •
      Time.fixedDiagonalUnit (R := centralRing K) (cut.red e) he') :=
    cut.transfer_free_fixedDiagonalUnit e he he' freeOld
  exact (nativeActualOriginalFreeMark_freeness_iff β j' p' split' (cut.red e) readFree he').mp freeNew

#print axioms nativeD5PublishedCentralGamma_bijective_of_freeRead
end HigherReconstruction.D5ActualAffine
end
