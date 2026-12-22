import HROriginalKMSixArcGlueTriple
import HROriginalKMOriginalArcChartFunctorLaws

/-! Diagonal and unchanged identity transitions for the actual first
arc chart pair family. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcGlueDiagonal

open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings HROriginalKMSixPairSwapRing
open HROriginalKMSixArcPairPrincipal HROriginalKMSixArcPairSwap HROriginalKMSixArcGlueTriple
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalArcChartFunctor HROriginalKMOriginalArcChartFunctorLaws
open HROriginalKMPrincipalRingScheme
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
open UniversalResidual W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (t : K) (a : Option (Fin 5))

omit [CharZero K] in
theorem originalSixPairSelf_den : originalSixPairFstDen K a a = 1 := by
  cases a with
  | none => rfl
  | some i =>
    simp only [originalSixPairFstDen, slotBand_self, pivotSwitchDenominator, switchDenominator, Finset.prod_empty, map_one]

omit [CharZero K] in
theorem originalSixArcPairSelf_den : originalSixArcPairFstDen K t a a = 1 := by
  unfold originalSixArcPairFstDen
  rw [originalSixPairSelf_den, map_one]

private theorem literalSpec_injective {X Y : CommRingCat.{u}} {f g : X ⟶ Y}
    (h : Spec.map f = Spec.map g) : f = g := by
  apply (cancel_mono (Scheme.ΓSpecIso Y).inv).mp
  rw [Scheme.ΓSpecIso_inv_naturality, Scheme.ΓSpecIso_inv_naturality, h]

theorem originalSixPairSwapRing_id : originalSixPairSwapRing K a a = 𝟙 _ := by
  cases a with
  | none => rfl
  | some i =>
    apply literalSpec_injective
    rw [Spec.map_id]
    exact vAtlasT_id K i

omit [CharZero K] in
private theorem firstArcOfId {A : Type u} [CommRing A] (q : HROriginalWireBase.Surface K →+* A)
    (f : A →+* A) (hf : f.comp q = q) (h : f = RingHom.id _) :
    originalChart_firstArcMap t q q f hf = RingHom.id _ := by
  subst f
  exact firstArcMap_id t q

theorem arcSixT_id : arcSixT K t a a = 𝟙 _ := by
  have h : originalSixArcPairSwapMap K t a a = RingHom.id _ :=
    firstArcOfId K t (originalSixSurfacePair K a a) _ _
      (congrArg (fun v => v.hom) (originalSixPairSwapRing_id K a))
  simp only [arcSixT, h, exactSpecMap, CommRingCat.ofHom_id, Spec.map_id]

theorem arcSixF_diag_iso : IsIso (arcSixF K t a a) := by
  letI := arcSixF_open K t a a
  let idX : arcSixChart K t a ⟶ arcSixChart K t a := 𝟙 _
  letI : IsOpenImmersion idX := inferInstanceAs (IsOpenImmersion (𝟙 (arcSixChart K t a)))
  have h₁ : Set.range (arcSixF K t a a).base =
      (↑(PrimeSpectrum.basicOpen (originalSixArcPairFstDen K t a a)) :
        Set (PrimeSpectrum (firstArcTensor t (originalSixSurfaceWhole K a)))) :=
    exactSpec_principalRange _ _ (originalSixArcPairFstPrincipalEquiv K t a a)
      (RingHom.ext (originalSixArcPairFstPrincipalEquiv_reads K t a a))
  have h : Set.range (arcSixF K t a a).base = Set.range idX.base := by
    rw [h₁, originalSixArcPairSelf_den]
    simp [idX]
  let e := IsOpenImmersion.isoOfRangeEq (arcSixF K t a a) idX h
  have he : e.hom ≫ idX = arcSixF K t a a :=
    IsOpenImmersion.isoOfRangeEq_hom_fac (arcSixF K t a a) idX h
  have eh : e.hom = arcSixF K t a a := by simpa only [idX, Category.comp_id] using he
  rw [← eh]
  infer_instance

#print axioms originalSixPairSwapRing_id
#print axioms arcSixT_id
#print axioms arcSixF_diag_iso

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixArcGlueDiagonal
