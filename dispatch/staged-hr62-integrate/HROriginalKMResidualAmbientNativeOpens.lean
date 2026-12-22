import D5GeoKMOriginalResidualAmbientRefinement
import HROriginalKMOpenIntersection

/-!
Native ordinary affine opens in one raw projective standard frame.
The large intersection is literally the localization at the union
of changed slots, not a separate abstract open with assumed arrows.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualAmbientNativeOpens

universe u
variable (K : Type u) [Field K]

abbrev nativeAmbientChart : Scheme.{u} := Spec (.of (Ambient K))
abbrev nativeAmbientSlotScheme (J : Finset (Fin 4)) : Scheme.{u} := Spec (.of (AmbientOverlap K J))

def nativeAmbientIncl (J : Finset (Fin 4)) : nativeAmbientSlotScheme K J ⟶ nativeAmbientChart K :=
  Spec.map (CommRingCat.ofHom (ambientOpen K J))

theorem nativeAmbientIncl_open (J : Finset (Fin 4)) : IsOpenImmersion (nativeAmbientIncl K J) :=
  IsOpenImmersion.of_isLocalization (S := AmbientOverlap K J) (switchDenominator K J)

attribute [local instance] nativeAmbientIncl_open

def nativeAmbientRestriction (J L : Finset (Fin 4)) (h : J ⊆ L) :
    nativeAmbientSlotScheme K L ⟶ nativeAmbientSlotScheme K J :=
  Spec.map (CommRingCat.ofHom (ambientOverlapRefinement K J L h))

theorem nativeAmbientRestriction_reads (J L : Finset (Fin 4)) (h : J ⊆ L) :
    nativeAmbientRestriction K J L h ≫ nativeAmbientIncl K J = nativeAmbientIncl K L := by
  have hr : (ambientOverlapRefinement K J L h).comp (ambientOpen K J) = ambientOpen K L :=
    RingHom.ext (ambientOverlapRefinement_read K J L h)
  simp only [nativeAmbientRestriction, nativeAmbientIncl, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr]

theorem nativeAmbientIncl_range (J : Finset (Fin 4)) :
    Set.range (nativeAmbientIncl K J).base =
      (↑(PrimeSpectrum.basicOpen (switchDenominator K J)) : Set (PrimeSpectrum (Ambient K))) :=
  PrimeSpectrum.localization_away_comap_range (AmbientOverlap K J) (switchDenominator K J)

private theorem nativeAmbient_primes (J : Finset (Fin 4)) (x : PrimeSpectrum (Ambient K)) :
    x ∈ PrimeSpectrum.basicOpen (switchDenominator K J) ↔
      ∀ j ∈ J, x ∈ PrimeSpectrum.basicOpen (MvPolynomial.X j : Ambient K) := by
  change (x ∈ PrimeSpectrum.basicOpen (∏ j ∈ J, MvPolynomial.X j)) ↔ _
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.prod_insert hj, PrimeSpectrum.basicOpen_mul]
    change (x ∈ PrimeSpectrum.basicOpen (MvPolynomial.X j : Ambient K) ∧
      x ∈ PrimeSpectrum.basicOpen (∏ k ∈ J, MvPolynomial.X k)) ↔ _
    constructor
    · rintro ⟨h₁, h₂⟩ k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact h₁
      · exact ih.mp h₂ k h
    · intro h
      exact ⟨h j (Finset.mem_insert_self _ _),
        ih.mpr (fun k hk => h k (Finset.mem_insert_of_mem hk))⟩

theorem nativeAmbientIncl_union_range (J L : Finset (Fin 4)) :
    Set.range (nativeAmbientIncl K (J ∪ L)).base =
      Set.range (nativeAmbientIncl K J).base ∩ Set.range (nativeAmbientIncl K L).base := by
  rw [nativeAmbientIncl_range, nativeAmbientIncl_range, nativeAmbientIncl_range]
  ext x
  change x ∈ PrimeSpectrum.basicOpen (switchDenominator K (J ∪ L)) ↔
    x ∈ PrimeSpectrum.basicOpen (switchDenominator K J) ∧ x ∈ PrimeSpectrum.basicOpen (switchDenominator K L)
  rw [nativeAmbient_primes, nativeAmbient_primes, nativeAmbient_primes]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Finset.mem_union.mpr (Or.inl hj)), fun j hj => h j (Finset.mem_union.mpr (Or.inr hj))⟩
  · rintro ⟨hJ, hL⟩ j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact hJ j hj
    · exact hL j hj

theorem nativeAmbient_union_pullback (J L : Finset (Fin 4)) :
    IsPullback (nativeAmbientRestriction K J (J ∪ L) Finset.subset_union_left)
      (nativeAmbientRestriction K L (J ∪ L) Finset.subset_union_right)
      (nativeAmbientIncl K J) (nativeAmbientIncl K L) := by
  have hJ := nativeAmbientRestriction_reads K J (J ∪ L) Finset.subset_union_left
  have hL := nativeAmbientRestriction_reads K L (J ∪ L) Finset.subset_union_right
  letI : IsOpenImmersion (nativeAmbientRestriction K J (J ∪ L) Finset.subset_union_left ≫ nativeAmbientIncl K J) := by
    rw [hJ]
    infer_instance
  refine Scheme.HROriginalKMOpenIntersection.isPullback_of_actual_range _ _ _ _ (hJ.trans hL.symm) ?_
  apply TopologicalSpace.Opens.ext
  change Set.range ((nativeAmbientRestriction K J (J ∪ L) Finset.subset_union_left) ≫ nativeAmbientIncl K J).base =
    Set.range (nativeAmbientIncl K J).base ∩ Set.range (nativeAmbientIncl K L).base
  rw [hJ]
  exact nativeAmbientIncl_union_range K J L

theorem nativeAmbientIncl_empty_iso : IsIso (nativeAmbientIncl K ∅) := by
  have hR : Set.range (nativeAmbientIncl K ∅).base = Set.range (𝟙 (nativeAmbientChart K)).base := by
    rw [nativeAmbientIncl_range]
    have hd : switchDenominator K ∅ = 1 := Finset.prod_empty
    rw [hd]
    change (↑(PrimeSpectrum.basicOpen (1 : Ambient K)) : Set (PrimeSpectrum (Ambient K))) = Set.range id
    simp
  let e := IsOpenImmersion.isoOfRangeEq (nativeAmbientIncl K ∅) (𝟙 (nativeAmbientChart K)) hR
  have h : e.hom = nativeAmbientIncl K ∅ := by
    simpa only [Category.comp_id] using
      (IsOpenImmersion.isoOfRangeEq_hom_fac (nativeAmbientIncl K ∅) (𝟙 (nativeAmbientChart K)) hR)
  rw [← h]
  infer_instance

#print axioms nativeAmbientRestriction_reads
#print axioms nativeAmbientIncl_union_range
#print axioms nativeAmbient_union_pullback
#print axioms nativeAmbientIncl_empty_iso

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalResidualAmbientNativeOpens
