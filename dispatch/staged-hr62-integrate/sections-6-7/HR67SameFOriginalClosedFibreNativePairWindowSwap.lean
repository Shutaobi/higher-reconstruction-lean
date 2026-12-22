import HigherReconstruction.HR67SameFOriginalClosedFibreNativePairWindow

/-! Swapping the actual ordinary overlap carries the same affine
window to the same lift with the two charts exchanged. Both genuine
projections determine this equality. The reduced window has the
same read after precomposition by its literal chart reduction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R A : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (W : X.Opens) (a b : Fin (nativeSameFFiniteAffineSize X))
  (ha : W ≤ nativeSameFFiniteAffineOpen X a) (hb : W ≤ nativeSameFFiniteAffineOpen X b)
  (eW : Spec A ≅ (W : Scheme))

theorem nativeSameFOriginalClosedFibreWindow_toPair_swap :
    nativeSameFOriginalClosedFibreWindow_toPair f W a b ha hb eW ≫
        newPairSwap (nativeSameFOriginalClosedFibreAtlasData f) a b =
      nativeSameFOriginalClosedFibreWindow_toPair f W b a hb ha eW := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  change nativeSameFOriginalClosedFibreWindow_toPair f W a b ha hb eW ≫ newPairSwap D a b =
    nativeSameFOriginalClosedFibreWindow_toPair f W b a hb ha eW
  apply newPair_hom_ext D b a
  · calc
      _ = nativeSameFOriginalClosedFibreWindow_toPair f W a b ha hb eW ≫ newPairRight D a b := by
        rw [Category.assoc, newPairSwap_left]
      _ = nativeSameFOriginalClosedFibreWindowLeg f W b hb :=
        nativeSameFOriginalClosedFibreWindow_toPair_right f W a b ha hb eW
      _ = _ := (nativeSameFOriginalClosedFibreWindow_toPair_left f W b a hb ha eW).symm
  · calc
      _ = nativeSameFOriginalClosedFibreWindow_toPair f W a b ha hb eW ≫ newPairLeft D a b := by
        rw [Category.assoc, newPairSwap_right]
      _ = nativeSameFOriginalClosedFibreWindowLeg f W a ha :=
        nativeSameFOriginalClosedFibreWindow_toPair_left f W a b ha hb eW
      _ = _ := (nativeSameFOriginalClosedFibreWindow_toPair_right f W b a hb ha eW).symm

theorem nativeSameFOriginalReducedClosedFibreWindow_toPair_swap :
    (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W)) ≫
        nativeSameFOriginalClosedFibreWindow_toPair f W a b ha hb eW) ≫
        newPairSwap (nativeSameFOriginalClosedFibreAtlasData f) a b =
      Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W)) ≫
        nativeSameFOriginalClosedFibreWindow_toPair f W b a hb ha eW := by
  rw [Category.assoc, nativeSameFOriginalClosedFibreWindow_toPair_swap f W a b ha hb eW]

#print axioms nativeSameFOriginalClosedFibreWindow_toPair_swap
#print axioms nativeSameFOriginalReducedClosedFibreWindow_toPair_swap
end HigherReconstruction.D5ActualAffine
end
