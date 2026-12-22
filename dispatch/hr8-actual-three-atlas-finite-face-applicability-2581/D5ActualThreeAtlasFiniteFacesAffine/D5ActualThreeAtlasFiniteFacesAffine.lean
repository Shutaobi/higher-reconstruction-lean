import D5ActualFinitePrincipalHasActualSpec
import D5ActualOriginalSixPrincipalPairPreimages
import D5ActualInverseSixPrincipalPairPreimages

/-! Each actual nonempty finite face of the three native six-covers
has an affine Spec presentation. The presentations are about the
given opens (and also work if the geometric intersection is empty). -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings
open HROriginalKMSixArcGlued HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalFiniteFace_hasSpec (s : Finset (Fin 6)) (hs : s.Nonempty) :
    ∃ R : CommRingCat.{u}, Nonempty (Spec R ≅
      (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s).toScheme) := by
  obtain ⟨a, ha⟩ := hs
  let b := nativeD5SixChartIndex a
  letI := nativeD5OriginalSixChartOpen K b
  obtain ⟨e, _⟩ := nativeActualFinitePrincipal_hasActualSpec
    (originalSixChartOpen K b) (nativeD5OriginalSixOrderedAtlas K) s ha rfl
    (fun x => originalSixPairFstDen K b (nativeD5SixChartIndex x))
    (fun x _ => nativeD5OriginalSixPair_preimage K a x)
  exact ⟨_, ⟨e⟩⟩

variable (c : K)

theorem nativeD5ArcFiniteFace_hasSpec (s : Finset (Fin 6)) (hs : s.Nonempty) :
    ∃ R : CommRingCat.{u}, Nonempty (Spec R ≅
      (nativeAtlasFiniteIntersection (nativeD5ArcSixOrderedAtlas K c) s).toScheme) := by
  obtain ⟨a, ha⟩ := hs
  let b := nativeD5SixChartIndex a
  letI := originalSixArcIncl_open K c b
  obtain ⟨e, _⟩ := nativeActualFinitePrincipal_hasActualSpec
    (originalSixArcIncl K c b) (nativeD5ArcSixOrderedAtlas K c) s ha rfl
    (fun x => originalSixArcPairFstDen K c b (nativeD5SixChartIndex x))
    (fun x _ => nativeD5ArcSixPair_preimage K c a x)
  exact ⟨_, ⟨e⟩⟩

variable (i : K) (hi : i ^ 2 = -1)

theorem nativeD5CompletedFiniteFace_hasSpec (s : Finset (Fin 6)) (hs : s.Nonempty) :
    ∃ R : CommRingCat.{u}, Nonempty (Spec R ≅
      (nativeAtlasFiniteIntersection (nativeD5CompletedSixOrderedAtlas K c i hi) s).toScheme) := by
  obtain ⟨a, ha⟩ := hs
  let b := nativeD5SixChartIndex a
  letI := originalSixCompletedIncl_open K c i hi b
  obtain ⟨e, _⟩ := nativeActualFinitePrincipal_hasActualSpec
    (originalSixCompletedIncl K c i hi b) (nativeD5CompletedSixOrderedAtlas K c i hi) s ha rfl
    (fun x => originalSixCompletedPairFstDen K c b (nativeD5SixChartIndex x) i hi)
    (fun x _ => nativeD5CompletedSixPair_preimage K c i hi a x)
  exact ⟨_, ⟨e⟩⟩

#print axioms nativeD5OriginalFiniteFace_hasSpec
#print axioms nativeD5ArcFiniteFace_hasSpec
#print axioms nativeD5CompletedFiniteFace_hasSpec
end HigherReconstruction.D5ActualAffine
end
