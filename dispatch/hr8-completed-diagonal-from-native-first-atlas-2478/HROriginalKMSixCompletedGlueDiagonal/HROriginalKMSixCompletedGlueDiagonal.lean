import HROriginalKMSixCompletedGlueTriple
import HROriginalKMSixArcGlueDiagonal

/-! Diagonal of the actual completed chart atlas: the same old
principal element 1 and the same identity transition. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedGlueDiagonal

open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixPairSwapRing HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap
open HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcGlueDiagonal HROriginalKMSixArcPairSwap
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcChartFunctorLaws
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t i : K) (hi : i ^ 2 = -1) (a : Option (Fin 5))

theorem originalSixCompletedPairSelf_den : originalSixCompletedPairFstDen K t a a i hi = 1 := by
  unfold originalSixCompletedPairFstDen
  rw [originalSixArcPairSelf_den, map_one]

private theorem secondArcOfId {A : Type u} [CommRing A] (q : HROriginalWireBase.Surface K →+* A)
    (f : A →+* A) (hf : f.comp q = q) (h : f = RingHom.id _) :
    originalChart_secondArcMap t q q f hf i hi = RingHom.id _ := by
  subst f
  exact secondArcMap_id t q i hi

theorem completedSixT_id : completedSixT K t i hi a a = 𝟙 _ := by
  have h : originalSixCompletedPairSwapMap K t a a i hi = RingHom.id _ :=
    secondArcOfId K t i hi (originalSixSurfacePair K a a) _ _
      (congrArg (fun v => v.hom) (originalSixPairSwapRing_id K a))
  simp only [completedSixT, h, exactSpecMap, CommRingCat.ofHom_id, Spec.map_id]

theorem completedSixF_diag_iso : IsIso (completedSixF K t i hi a a) := by
  letI := completedSixF_open K t i hi a a
  let idX : completedSixChart K t i hi a ⟶ completedSixChart K t i hi a := 𝟙 _
  letI : IsOpenImmersion idX := inferInstanceAs (IsOpenImmersion (𝟙 (completedSixChart K t i hi a)))
  have h₁ : Set.range (completedSixF K t i hi a a).base =
      (↑(PrimeSpectrum.basicOpen (originalSixCompletedPairFstDen K t a a i hi)) :
        Set (PrimeSpectrum (secondCompletedArcTensor t (originalSixSurfaceWhole K a) i hi))) :=
    exactSpec_principalRange _ _ (originalSixCompletedPairFstPrincipalEquiv K t a a i hi)
      (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K t a a i hi))
  have h : Set.range (completedSixF K t i hi a a).base = Set.range idX.base := by
    rw [h₁, originalSixCompletedPairSelf_den]
    simp [idX]
  let e := IsOpenImmersion.isoOfRangeEq (completedSixF K t i hi a a) idX h
  have he : e.hom ≫ idX = completedSixF K t i hi a a :=
    IsOpenImmersion.isoOfRangeEq_hom_fac (completedSixF K t i hi a a) idX h
  have eh : e.hom = completedSixF K t i hi a a := by simpa only [idX, Category.comp_id] using he
  rw [← eh]
  infer_instance

#print axioms completedSixT_id
#print axioms completedSixF_diag_iso

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixCompletedGlueDiagonal
