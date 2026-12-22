import D5ActualOriginalCechWindowAnchor
import D5ActualOriginalSixAffineTensorApplicability

/-! On an actual nonempty affine face the Čech windows are the
original finite intersections, even for the augmentation window.
The coefficients below are sections of the same original T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem nativeD5OriginalCechWindow_index_nonempty
    {t : Finset (Fin 6)} (ht : t.Nonempty) (s : Finset (Fin 6)) : (t ∪ s).Nonempty :=
  ⟨ht.choose, Finset.mem_union.mpr (Or.inl ht.choose_spec)⟩

theorem nativeD5OriginalCechFiniteWindow_hasSpec (t s : Finset (Fin 6)) (ht : t.Nonempty) :
    NativeActualHasSpec (nativeD5OriginalCechWindow K
      (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) t) s) := by
  rw [nativeD5OriginalCechWindow_finiteFace_union]
  exact nativeD5OriginalFiniteFace_hasSpec K (t ∪ s) (nativeD5OriginalCechWindow_index_nonempty ht s)

theorem nativeD5OriginalCechFiniteWindow_T_finiteProjective
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a))
    (t s : Finset (Fin 6)) (ht : t.Nonempty) :
    let W := nativeD5OriginalCechWindow K
      (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) t) s
    Module.Finite (chartRing W) (chartSections W T) ∧
      Module.Projective (chartRing W) (chartSections W T) := by
  dsimp only
  rw [nativeD5OriginalCechWindow_finiteFace_union]
  let P := nativeD5OriginalSixLocalizedFaces K T point
  have h := nativeD5OriginalCechWindow_index_nonempty ht s
  exact ⟨P.fin (t ∪ s) h, P.proj (t ∪ s) h⟩

theorem nativeD5OriginalCechWindow_sectionsAboveFive_subsingleton
    (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
    (n : ℕ) (hn : 6 ≤ n) :
    Subsingleton (∀ s : Intersection 6 n, chartSections (nativeD5OriginalCechWindow K V s.val) T) := by
  refine ⟨fun x y => funext fun s => ?_⟩
  have bound := Finset.card_le_univ s.val
  rw [Fintype.card_fin, s.property] at bound
  omega

#print axioms nativeD5OriginalCechFiniteWindow_hasSpec
#print axioms nativeD5OriginalCechFiniteWindow_T_finiteProjective
#print axioms nativeD5OriginalCechWindow_sectionsAboveFive_subsingleton
end HigherReconstruction.D5ActualAffine
end
