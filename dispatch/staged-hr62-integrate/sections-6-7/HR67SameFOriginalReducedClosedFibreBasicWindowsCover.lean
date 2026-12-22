import HigherReconstruction.HR67SameFOriginalOrdinaryClosedFibreBasicWindowsCover
import HigherReconstruction.HR67SameFClosedFibreChartReductionSpecSurjective

/-! Reduce each actual basic window of the same ordinary pair, using its
literal radical quotient. The image of each window is unchanged, so the
same actual upstairs coverage applies. Only the sources are reduced here;
the target remains the original ordinary pair. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b : Fin (nativeSameFFiniteAffineSize X))

local instance nativeSameFReducedPairWindowsChartCommRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

abbrev nativeSameFOriginalReducedClosedFibreBasicIndex_toPair
    (t : nativeSameFFiniteOldPairBasicIndex X a b) :
    Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f
      (nativeSameFFiniteOldPairBasicOpen X a b t))) ⟶
      newPair (nativeSameFOriginalClosedFibreAtlasData f) a b :=
  Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f
      (nativeSameFFiniteOldPairBasicOpen X a b t))) ≫
    nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t

theorem nativeSameFOriginalReducedClosedFibreBasicIndex_toPair_range
    (t : nativeSameFFiniteOldPairBasicIndex X a b) :
    Set.range (nativeSameFOriginalReducedClosedFibreBasicIndex_toPair f a b t).base =
      Set.range (nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t).base :=
  nativeSameFClosedFibreChartReductionSpec_comp_range f (nativeSameFFiniteOldPairBasicOpen X a b t)
    (nativeSameFOriginalClosedFibreBasicIndex_toPair f a b t)

theorem nativeSameFOriginalReducedClosedFibreBasicWindows_cover
    (x : newPair (nativeSameFOriginalClosedFibreAtlasData f) a b) :
    ∃ t : nativeSameFFiniteOldPairBasicIndex X a b,
      ∃ y : Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f
          (nativeSameFFiniteOldPairBasicOpen X a b t))),
        (nativeSameFOriginalReducedClosedFibreBasicIndex_toPair f a b t).base y = x := by
  obtain ⟨t, y, hy⟩ := nativeSameFOriginalClosedFibreBasicWindows_cover f a b x
  have hr : x ∈ Set.range (nativeSameFOriginalReducedClosedFibreBasicIndex_toPair f a b t).base := by
    rw [nativeSameFOriginalReducedClosedFibreBasicIndex_toPair_range f a b t]
    exact ⟨y, hy⟩
  obtain ⟨z, hz⟩ := hr
  exact ⟨t, z, hz⟩

#print axioms nativeSameFOriginalReducedClosedFibreBasicIndex_toPair_range
#print axioms nativeSameFOriginalReducedClosedFibreBasicWindows_cover
end HigherReconstruction.D5ActualAffine
end
