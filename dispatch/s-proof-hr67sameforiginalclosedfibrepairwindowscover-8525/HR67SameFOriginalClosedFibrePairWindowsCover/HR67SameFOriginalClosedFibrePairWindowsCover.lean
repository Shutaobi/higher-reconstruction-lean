import HigherReconstruction.HR67SameFOriginalClosedFibreAtlas
import HigherReconstruction.HR67SameFNativeFiniteOldPairBasicCover

/-! Conditional window assembly on the actual ordinary closed-fibre pair.
Its points lie over the old overlap by the two actual legs. The proved
old basic-open cover gives a window at each of those points. Only the
range equality for each proposed ordinary window arrow is an input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

local instance nativeSameFPairWindowCoverChartRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

private theorem nativeSameFOriginalClosedFibreChartIntoOld_mem
    (a : Fin (nativeSameFFiniteAffineSize X))
    (y : (nativeSameFOriginalClosedFibreAtlasData f).chart a) :
    (chartIntoOld (nativeSameFOriginalClosedFibreAtlasData f) a).base y ∈
      nativeSameFFiniteAffineOpen X a := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let C := nativeSameFFiniteGammaAffineCover X
  let j := nativeSameFFiniteAffineOldIncl X a
  let e := nativeSameFFiniteGammaAffineChartIso X a
  have hc : C.f a = e.hom ≫ j := nativeSameFFiniteGammaAffineIncl_reads X a
  change (D.old a ≫ C.f a).base y ∈ (j.opensRange : Set X)
  rw [hc, Scheme.comp_base_apply, Scheme.comp_base_apply]
  change j.base (e.hom.base ((D.old a).base y)) ∈ Set.range j.base
  exact ⟨e.hom.base ((D.old a).base y), rfl⟩

variable (a b : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalClosedFibrePairIntoOld_mem_overlap
    (x : newPair (nativeSameFOriginalClosedFibreAtlasData f) a b) :
    (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b ≫
      chartIntoOld (nativeSameFOriginalClosedFibreAtlasData f) a).base x ∈
        nativeSameFFiniteOldPairOverlapOpen X a b := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let g : newPair D a b ⟶ X := newPairLeft D a b ≫ chartIntoOld D a
  change (g.base x ∈ nativeSameFFiniteAffineOpen X a) ∧
    (g.base x ∈ nativeSameFFiniteAffineOpen X b)
  constructor
  · change (newPairLeft D a b ≫ chartIntoOld D a).base x ∈ nativeSameFFiniteAffineOpen X a
    rw [Scheme.comp_base_apply]
    exact nativeSameFOriginalClosedFibreChartIntoOld_mem f a ((newPairLeft D a b).base x)
  · change (newPairLeft D a b ≫ chartIntoOld D a).base x ∈ nativeSameFFiniteAffineOpen X b
    rw [newPair_agrees_in_old D a b, Scheme.comp_base_apply]
    exact nativeSameFOriginalClosedFibreChartIntoOld_mem f b ((newPairRight D a b).base x)

theorem nativeSameFOriginalClosedFibrePairWindowsCover_of_range
    (w : ∀ t : nativeSameFFiniteOldPairBasicIndex X a b,
      Spec (CommRingCat.of (NativeSameFClosedFibreChartRing f (nativeSameFFiniteOldPairBasicOpen X a b t))) ⟶
        newPair (nativeSameFOriginalClosedFibreAtlasData f) a b)
    (hw : ∀ t, Set.range (w t).base =
      (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b ≫
        chartIntoOld (nativeSameFOriginalClosedFibreAtlasData f) a).base ⁻¹'
          (nativeSameFFiniteOldPairBasicOpen X a b t : Set X)) :
    ∀ x : newPair (nativeSameFOriginalClosedFibreAtlasData f) a b,
      ∃ t, ∃ y, (w t).base y = x := by
  intro x
  let z := (newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a b ≫
    chartIntoOld (nativeSameFOriginalClosedFibreAtlasData f) a).base x
  have hz : z ∈ nativeSameFFiniteOldPairOverlapOpen X a b :=
    nativeSameFOriginalClosedFibrePairIntoOld_mem_overlap f a b x
  rw [← nativeSameFFiniteOldPairBasicOpen_cover X a b] at hz
  obtain ⟨t, ht⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  have hy : x ∈ Set.range (w t).base := by
    rw [hw t]
    exact ht
  obtain ⟨y, hy⟩ := hy
  exact ⟨t, y, hy⟩

#print axioms nativeSameFOriginalClosedFibrePairIntoOld_mem_overlap
#print axioms nativeSameFOriginalClosedFibrePairWindowsCover_of_range
end HigherReconstruction.D5ActualAffine
end
