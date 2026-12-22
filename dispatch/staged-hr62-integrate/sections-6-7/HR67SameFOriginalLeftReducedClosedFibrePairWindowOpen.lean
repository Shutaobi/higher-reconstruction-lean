import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePair
import HigherReconstruction.HR67SameFFiniteClosedFibreBasicOpenReductionCartesian
import HigherReconstruction.HR67SameFOriginalOrdinaryClosedFibreFaceRange

/-! The original reduced basic windows are open in V_ab. We use the
literal ordinary face pullback and then the verified reduced-basic
pullback, rather than installing a different affine localization model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u

private theorem nativeSameFWindowFirst_isOpenImmersion_of_pullback
    {S A B T : Scheme.{u}} {g : B ⟶ S} [IsOpenImmersion g]
    {p : A ⟶ S} {a : T ⟶ A} {b : T ⟶ B} (h : IsPullback a b p g) :
    IsOpenImmersion a := by
  let e := h.isoPullback
  have he : e.hom ≫ pullback.fst p g = a := h.isoPullback_hom_fst
  rw [← he]
  letI : IsIso e.hom := inferInstance
  infer_instance

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b : Fin (nativeSameFFiniteAffineSize X))
  (t : nativeSameFFiniteOldPairBasicIndex X a b)

local instance nativeSameFLeftReducedPairWindowChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_open :
    IsOpenImmersion (nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair f a b t) := by
  let U := nativeSameFFiniteAffineOpen X a
  let W := nativeSameFFiniteOldPairBasicOpen X a b t
  let ha : W ≤ U := nativeSameFFiniteOldPairBasicOpen_le_left X a b t
  let j := nativeSameFFiniteAffineOldIncl X a
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X a
  let eU := nativeSameFFiniteAffineRangeIso X a
  let eW : Spec (CommRingCat.of (Localization.Away t.val)) ≅ (W : Scheme) :=
    nativeActualPrincipalOpenIso j W t.val (nativeActualChartBasicOpen_le j t.val)
      (nativeActualChartBasicOpen_preimage j t.val)
  let jU := nativeSameFOpenSpecGammaIncl U eU
  let jW := nativeSameFOpenSpecGammaIncl W eW
  let d := Spec.map (X.presheaf.map (homOfLE ha).op)
  letI : IsOpenImmersion jU := nativeSameFOpenSpecGammaIncl_open U eU
  have hj : d ≫ jU = jW := nativeSameFOpenSpecGammaIncl_face U W ha eU eW
  letI : IsOpenImmersion (d ≫ jU) := by
    rw [hj]
    exact nativeSameFOpenSpecGammaIncl_open W eW
  letI : IsOpenImmersion d := IsOpenImmersion.of_comp d jU
  let dQ := Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreFaceRead f U W ha))
  have hQ : IsPullback dQ
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f W))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nativeSameFClosedFibreChartIdeal f U)))) d :=
    nativeSameFClosedFibreFace_isPullback_overAffine f U W ha eU eW
  letI : IsOpenImmersion dQ := nativeSameFWindowFirst_isOpenImmersion_of_pullback hQ
  let dR := nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftVertex f a b t
  have hR : IsPullback dR
      (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W)))
      (nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a) dQ :=
    (nativeSameFFiniteClosedFibreBasicOpenReduction_isPullback f a t.val).flip
  letI : IsOpenImmersion dR := nativeSameFWindowFirst_isOpenImmersion_of_pullback hR
  let p := nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair f a b t
  let l := nativeSameFOriginalLeftReducedClosedFibrePair_left f a b
  letI : IsOpenImmersion l := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a b
  have hp : p ≫ l = dR := nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_left f a b t
  letI : IsOpenImmersion (p ≫ l) := by
    rw [hp]
    exact inferInstanceAs (IsOpenImmersion dR)
  exact IsOpenImmersion.of_comp p l

#print axioms nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_open
end HigherReconstruction.D5ActualAffine
end
