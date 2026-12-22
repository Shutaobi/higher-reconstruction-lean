import HigherReconstruction.HR67SameFOriginalOrdinaryClosedFibrePairWindowRange
import HigherReconstruction.HR67SameFOriginalClosedFibreNativeBasicPairWindow
import HigherReconstruction.HR67SameFOriginalClosedFibrePairWindowsCover

/-! Turn the old basic-window indexing into an actual coverage of the
same ordinary upstairs pair. Each map is the existing basic-window lift,
not merely an arrow supplied with an assumed image formula. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b : Fin (nativeSameFFiniteAffineSize X))

abbrev nativeSameFOriginalClosedFibreBasicIndex_toPair (t : nativeSameFFiniteOldPairBasicIndex X a b) :
    nativeSameFOriginalClosedFibreAffineWindow f (nativeSameFFiniteOldPairBasicOpen X a b t) ⟶
      newPair (nativeSameFOriginalClosedFibreAtlasData f) a b :=
  nativeSameFOriginalClosedFibreBasicWindow_toPair f a b t.val
    (nativeSameFFiniteOldPairBasicOpen_le_right X a b t)

theorem nativeSameFOriginalClosedFibreBasicIndex_toPair_range
    (t : nativeSameFFiniteOldPairBasicIndex X a b) :
    Set.range (nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t).base =
      (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b ≫
        chartIntoOld (nativeSameFOriginalClosedFibreAtlasData f) a).base ⁻¹'
          (nativeSameFFiniteOldPairBasicOpen X a b t : Set X) := by
  let j := nativeSameFFiniteAffineOldIncl X a
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X a
  let W := nativeSameFFiniteOldPairBasicOpen X a b t
  let eW : Spec (CommRingCat.of (Localization.Away t.val)) ≅ (W : Scheme) :=
    nativeActualPrincipalOpenIso j W t.val
      (nativeActualChartBasicOpen_le j t.val) (nativeActualChartBasicOpen_preimage j t.val)
  let ha : W ≤ nativeSameFFiniteAffineOpen X a :=
    nativeSameFFiniteOldPairBasicOpen_le_left X a b t
  let hb : W ≤ nativeSameFFiniteAffineOpen X b :=
    nativeSameFFiniteOldPairBasicOpen_le_right X a b t
  exact nativeSameFOriginalClosedFibreWindow_range_of_left f W a b ha eW
    (nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t)
    (nativeSameFOriginalClosedFibreBasicWindow_toPair_left f a b t.val hb)

theorem nativeSameFOriginalClosedFibreBasicWindows_cover
    (x : newPair (nativeSameFOriginalClosedFibreAtlasData f) a b) :
    ∃ t : nativeSameFFiniteOldPairBasicIndex X a b,
      ∃ y : nativeSameFOriginalClosedFibreAffineWindow f (nativeSameFFiniteOldPairBasicOpen X a b t),
        (nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t).base y = x :=
  nativeSameFOriginalClosedFibrePairWindowsCover_of_range f a b
    (nativeSameFOriginalClosedFibreBasicIndex_toPair f a b)
    (nativeSameFOriginalClosedFibreBasicIndex_toPair_range f a b) x

#print axioms nativeSameFOriginalClosedFibreBasicIndex_toPair_range
#print axioms nativeSameFOriginalClosedFibreBasicWindows_cover
end HigherReconstruction.D5ActualAffine
end
