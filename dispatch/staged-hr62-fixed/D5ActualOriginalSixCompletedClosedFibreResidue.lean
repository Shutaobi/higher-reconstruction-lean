import D5ActualOriginalSixCompletedClosedFibreSupport
import D5ActualChartResidueFiberCoordinates

/-! On any actual completed chart point above the original closed
target, the induced residue character factors through the original
K-valued residue, with its literal constant section. This does
not replace a nonrational chart point's own residue field by K. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5ActualCompletedChartResidueCharacter (a : Option (Fin 5))
    (x : PrimeSpectrum (NativeD5ActualCompletedChartRing K c i hi a)) :
    Local.BaseRing c →+* nativeActualChartResidueField x :=
  (algebraMap (NativeD5ActualCompletedChartRing K c i hi a) (nativeActualChartResidueField x)).comp
    (nativeD5ActualCompletedChartContractionRingHom K c i hi a)

theorem nativeD5ActualCompletedChartResidueCharacter_ker (a : Option (Fin 5))
    (x : PrimeSpectrum (NativeD5ActualCompletedChartRing K c i hi a))
    (atClosed : (originalSixCompletedContraction K c i hi).base ((originalSixCompletedIncl K c i hi a).base x) =
      nativeActualCompletedClosedOrigin c) :
    RingHom.ker (nativeD5ActualCompletedChartResidueCharacter K c i hi a x) = maximal c := by
  change RingHom.ker ((algebraMap (NativeD5ActualCompletedChartRing K c i hi a)
      (nativeActualChartResidueField x)).comp (nativeD5ActualCompletedChartContractionRingHom K c i hi a)) = maximal c
  rw [← RingHom.comap_ker, nativeActualChartResidueField_point_ker]
  have h := (nativeD5ActualCompletedChartContractionPoint K c i hi a x).symm.trans atClosed
  exact congrArg PrimeSpectrum.asIdeal h

theorem nativeD5ActualCompletedChartResidueCharacter_reads (a : Option (Fin 5))
    (x : PrimeSpectrum (NativeD5ActualCompletedChartRing K c i hi a))
    (atClosed : (originalSixCompletedContraction K c i hi).base ((originalSixCompletedIncl K c i hi a).base x) =
      nativeActualCompletedClosedOrigin c) (v : Local.BaseRing c) :
    nativeD5ActualCompletedChartResidueCharacter K c i hi a x v =
      nativeD5ActualCompletedChartResidueCharacter K c i hi a x (nativeActualCompletedResidueConstant c (residue c v)) := by
  let χ := nativeD5ActualCompletedChartResidueCharacter K c i hi a x
  have h : v - nativeActualCompletedResidueConstant c (residue c v) ∈ RingHom.ker χ := by
    rw [nativeD5ActualCompletedChartResidueCharacter_ker K c i hi a x atClosed, residue_max c, RingHom.mem_ker,
      map_sub, nativeActualCompletedResidueConstant_read, sub_self]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact RingHom.mem_ker.mp h

#print axioms nativeD5ActualCompletedChartResidueCharacter_ker
#print axioms nativeD5ActualCompletedChartResidueCharacter_reads
end HigherReconstruction.D5ActualAffine
end
