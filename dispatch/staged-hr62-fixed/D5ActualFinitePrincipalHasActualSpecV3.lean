import Mathlib.AlgebraicGeometry.Restrict
import D5ActualAtlasFinitePrincipalIntersections

/-! A genuine nonempty intersection of the given atlas, known to
be principal on one of its exact Spec charts, is the corresponding
literal Spec localization as an open of the original scheme.
No affine–Γ adjunction or separate affine carrier is assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators
universe u v
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

def nativeActualSpecPrincipalInclusion (r : R) :
    Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))

theorem nativeActualSpecPrincipalInclusion_range (r : R) :
    Set.range (nativeActualSpecPrincipalInclusion r).base =
      ((PrimeSpectrum.basicOpen r : (Spec R).Opens) : Set (Spec R)) :=
  (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r).symm

instance nativeActualSpecPrincipalInclusion_isOpen (r : R) :
    IsOpenImmersion (nativeActualSpecPrincipalInclusion r) := by
  unfold nativeActualSpecPrincipalInclusion
  infer_instance

theorem nativeActualPrincipalChartComposite_range
    (j : Spec R ⟶ X) [IsOpenImmersion j] (U : X.Opens) (r : R)
    (inside : U ≤ j.opensRange) (read : j ⁻¹ᵁ U = PrimeSpectrum.basicOpen r) :
    ((nativeActualSpecPrincipalInclusion r) ≫ j).opensRange = U := by
  letI := nativeActualSpecPrincipalInclusion_isOpen r
  apply SetLike.coe_injective
  change Set.range (((nativeActualSpecPrincipalInclusion r) ≫ j).base) = (U : Set X)
  rw [Scheme.comp_base, TopCat.coe_comp, Set.range_comp, nativeActualSpecPrincipalInclusion_range]
  have h : ((PrimeSpectrum.basicOpen r : (Spec R).Opens) : Set (Spec R)) = j.base ⁻¹' (U : Set X) :=
    congrArg (fun V : (Spec R).Opens => (V : Set (Spec R))) read.symm
  rw [h]
  exact Set.image_preimage_eq_of_subset inside

def nativeActualPrincipalChartIsoOver
    (j : Spec R ⟶ X) [IsOpenImmersion j] (U : X.Opens) (r : R)
    (inside : U ≤ j.opensRange) (read : j ⁻¹ᵁ U = PrimeSpectrum.basicOpen r) :
    Spec (CommRingCat.of (Localization.Away r)) ≅ U.toScheme := by
  letI := nativeActualSpecPrincipalInclusion_isOpen r
  exact ((nativeActualSpecPrincipalInclusion r) ≫ j).isoOpensRange ≪≫
    X.isoOfEq (nativeActualPrincipalChartComposite_range j U r inside read)

theorem nativeActualPrincipalChartIsoOver_reads
    (j : Spec R ⟶ X) [IsOpenImmersion j] (U : X.Opens) (r : R)
    (inside : U ≤ j.opensRange) (read : j ⁻¹ᵁ U = PrimeSpectrum.basicOpen r) :
    (nativeActualPrincipalChartIsoOver j U r inside read).hom ≫ U.ι =
      nativeActualSpecPrincipalInclusion r ≫ j := by
  letI := nativeActualSpecPrincipalInclusion_isOpen r
  simp only [nativeActualPrincipalChartIsoOver, Iso.trans_hom, Category.assoc,
    Scheme.isoOfEq_hom_ι, Scheme.Hom.isoOpensRange_hom_ι]

theorem nativeActualFinitePrincipal_hasActualSpec
    {I : Type v} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (U : I → X.Opens) (s : Finset I) {a : I} (ha : a ∈ s)
    (actual : U a = j.opensRange) (r : I → R)
    (principal : ∀ i ∈ s, j ⁻¹ᵁ U i = PrimeSpectrum.basicOpen (r i)) :
    ∃ e : Spec (CommRingCat.of (Localization.Away (∏ i ∈ s, r i))) ≅
      (nativeAtlasFiniteIntersection U s).toScheme,
      e.hom ≫ (nativeAtlasFiniteIntersection U s).ι =
        nativeActualSpecPrincipalInclusion (∏ i ∈ s, r i) ≫ j := by
  classical
  have inc : ({a} : Finset I) ⊆ s := Finset.singleton_subset_iff.mpr ha
  have hsub := nativeAtlasFiniteIntersection_subset U inc
  have inside : nativeAtlasFiniteIntersection U s ≤ j.opensRange := by
    simpa only [nativeAtlasFiniteIntersection, Finset.inf_singleton, actual] using hsub
  have read := nativeAtlasFiniteIntersection_preimage_eq_principal j U s r principal
  exact ⟨nativeActualPrincipalChartIsoOver j _ _ inside read,
    nativeActualPrincipalChartIsoOver_reads j _ _ inside read⟩

#print axioms nativeActualSpecPrincipalInclusion_range
#print axioms nativeActualPrincipalChartIsoOver_reads
#print axioms nativeActualFinitePrincipal_hasActualSpec
end HigherReconstruction.D5ActualAffine
end
