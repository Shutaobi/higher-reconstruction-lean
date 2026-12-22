import D5ActualCechOriginalFacesFromPrincipalAtlas
import D5ActualOriginalSixPrincipalPairPreimages
import D5ActualInverseSixPrincipalPairPreimages

/-! Build the actual localized Čech faces for a specified sheaf
on each of the three actual six-covers. Only the old sheaf's
pointwise finite free data on the relevant genuine chart remain
as input; no ring or section localization squares are axioms. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings
open HROriginalKMSixArcGlued HROriginalKMSixArcPairPrincipal HROriginalKMOriginalArcChartCompletedRings
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalSixLocalizedFaces (T : (literalSixChartScheme K).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a)) :
    NativeActualCechLocalizedFaces (nativeD5OriginalSixOrderedAtlas K) T := by
  let R := fun a : Fin 6 => originalSixChartRing K (nativeD5SixChartIndex a)
  let j : ∀ a : Fin 6, Spec (R a) ⟶ literalSixChartScheme K :=
    fun a => originalSixChartOpen K (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (j a) := fun a => nativeD5OriginalSixChartOpen K (nativeD5SixChartIndex a)
  exact nativeActualCechLocalizedFaces_of_principalAtlas T (nativeD5OriginalSixOrderedAtlas K) R j
    (fun _ => rfl) (fun a b => originalSixPairFstDen K (nativeD5SixChartIndex a) (nativeD5SixChartIndex b))
    (nativeD5OriginalSixPair_preimage K) hT

variable (c : K)

def nativeD5ArcSixLocalizedFaces (T : (originalSixArcGlued K c).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5ArcSixOrderedAtlas K c a)) :
    NativeActualCechLocalizedFaces (nativeD5ArcSixOrderedAtlas K c) T := by
  let R := fun a : Fin 6 => CommRingCat.of (firstArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)))
  let j : ∀ a : Fin 6, Spec (R a) ⟶ originalSixArcGlued K c :=
    fun a => originalSixArcIncl K c (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (j a) := fun a => originalSixArcIncl_open K c (nativeD5SixChartIndex a)
  exact nativeActualCechLocalizedFaces_of_principalAtlas T (nativeD5ArcSixOrderedAtlas K c) R j
    (fun _ => rfl)
    (fun a b => originalSixArcPairFstDen K c (nativeD5SixChartIndex a) (nativeD5SixChartIndex b))
    (nativeD5ArcSixPair_preimage K c) hT

variable (i : K) (hi : i ^ 2 = -1)

def nativeD5CompletedSixLocalizedFaces (T : (originalSixCompletedGlued K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5CompletedSixOrderedAtlas K c i hi a)) :
    NativeActualCechLocalizedFaces (nativeD5CompletedSixOrderedAtlas K c i hi) T := by
  let R := fun a : Fin 6 => CommRingCat.of
    (secondCompletedArcTensor c (originalSixSurfaceWhole K (nativeD5SixChartIndex a)) i hi)
  let j : ∀ a : Fin 6, Spec (R a) ⟶ originalSixCompletedGlued K c i hi :=
    fun a => originalSixCompletedIncl K c i hi (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (j a) := fun a => originalSixCompletedIncl_open K c i hi (nativeD5SixChartIndex a)
  exact nativeActualCechLocalizedFaces_of_principalAtlas T (nativeD5CompletedSixOrderedAtlas K c i hi) R j
    (fun _ => rfl)
    (fun a b => originalSixCompletedPairFstDen K c (nativeD5SixChartIndex a) (nativeD5SixChartIndex b) i hi)
    (nativeD5CompletedSixPair_preimage K c i hi) hT

#print axioms nativeD5OriginalSixLocalizedFaces
#print axioms nativeD5ArcSixLocalizedFaces
#print axioms nativeD5CompletedSixLocalizedFaces
end HigherReconstruction.D5ActualAffine
end
