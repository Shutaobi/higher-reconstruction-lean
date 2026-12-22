import D5ActualOriginalSixLocalizedFaces
import D5ActualCechOriginalOverlapFromPrincipalAtlas

/-! Actual zero-slot overlaps for the two inherited native covers.
This uses their genuine pair chart restriction and the same sheaf
on the corresponding scheme, not an abstract open of the same ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalKMSixArcGlued HROriginalKMSixArcPairPrincipal HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c : K)

def nativeD5ArcSixCechZeroOverlap (T : (originalSixArcGlued K c).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5ArcSixOrderedAtlas K c a))
    (s t : Intersection 6 0) :
    NativeOriginalAtlasOverlapData T
      (nativeActualCechZeroOpen (nativeD5ArcSixOrderedAtlas K c) s)
      (nativeActualCechZeroOpen (nativeD5ArcSixOrderedAtlas K c) t) := by
  let R := fun a : Fin 6 => CommRingCat.of (firstArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)))
  let j : ∀ a : Fin 6, Spec (R a) ⟶ originalSixArcGlued K c :=
    fun a => originalSixArcIncl K c (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (j a) := fun a => originalSixArcIncl_open K c (nativeD5SixChartIndex a)
  exact nativeActualCechZeroOverlap_of_principalAtlas T (nativeD5ArcSixOrderedAtlas K c) R j
    (fun _ => rfl)
    (fun a b => originalSixArcPairFstDen K c (nativeD5SixChartIndex a) (nativeD5SixChartIndex b))
    (nativeD5ArcSixPair_preimage K c) hT s t

variable (i : K) (hi : i ^ 2 = -1)

def nativeD5CompletedSixCechZeroOverlap (T : (originalSixCompletedGlued K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5CompletedSixOrderedAtlas K c i hi a))
    (s t : Intersection 6 0) :
    NativeOriginalAtlasOverlapData T
      (nativeActualCechZeroOpen (nativeD5CompletedSixOrderedAtlas K c i hi) s)
      (nativeActualCechZeroOpen (nativeD5CompletedSixOrderedAtlas K c i hi) t) := by
  let R := fun a : Fin 6 => CommRingCat.of
    (secondCompletedArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)) i hi)
  let j : ∀ a : Fin 6, Spec (R a) ⟶ originalSixCompletedGlued K c i hi :=
    fun a => originalSixCompletedIncl K c i hi (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (j a) := fun a => originalSixCompletedIncl_open K c i hi (nativeD5SixChartIndex a)
  exact nativeActualCechZeroOverlap_of_principalAtlas T (nativeD5CompletedSixOrderedAtlas K c i hi) R j
    (fun _ => rfl)
    (fun a b => originalSixCompletedPairFstDen K c (nativeD5SixChartIndex a) (nativeD5SixChartIndex b) i hi)
    (nativeD5CompletedSixPair_preimage K c i hi) hT s t

#print axioms nativeD5ArcSixCechZeroOverlap
#print axioms nativeD5CompletedSixCechZeroOverlap
end HigherReconstruction.D5ActualAffine
end
