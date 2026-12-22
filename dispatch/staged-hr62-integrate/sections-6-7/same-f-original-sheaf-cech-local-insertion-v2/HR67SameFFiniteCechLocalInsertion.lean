import HigherReconstruction.HR67SameFFiniteCechStructureSlotComposition

/-! The local carrier for the contraction of the original sheaf Čech
complex. An insertion of a fixed chart containing W does not change
the section slot on W. This checks the actual slot restriction map,
not just a bijection of section types. No global exactness follows
from this assertion on W. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable (X : Scheme.{u}) [CompactSpace X]

theorem nativeSameFFiniteCechStructureSlotOpen_insert
    (e : Fin (nativeSameFFiniteAffineSize X)) (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    nativeSameFFiniteCechStructureSlotOpen X (insert e s) =
      nativeSameFFiniteAffineOpen X e ⊓ nativeSameFFiniteCechStructureSlotOpen X s := by
  change (insert e s).inf (nativeSameFFiniteAffineOpen X) =
    nativeSameFFiniteAffineOpen X e ⊓ s.inf (nativeSameFFiniteAffineOpen X)
  exact Finset.inf_insert

theorem nativeSameFFiniteCechStructureSlotRestriction_app_bijective_of_cut
    (W : X.Opens) {s t : Finset (Fin (nativeSameFFiniteAffineSize X))} (a : s ⊆ t)
    (cut : W ⊓ nativeSameFFiniteCechStructureSlotOpen X s ≤
      nativeSameFFiniteCechStructureSlotOpen X t) :
    Function.Bijective
      ((nativeSameFFiniteCechStructureSlotRestriction X a).val.app (op W)).hom := by
  let U := nativeSameFFiniteCechStructureSlotOpen X s
  let V := nativeSameFFiniteCechStructureSlotOpen X t
  let h : V ≤ U := nativeAtlasFiniteIntersection_subset (nativeSameFFiniteAffineOpen X) a
  let p : (V : Scheme) ⟶ U := X.homOfLE h
  letI : IsOpenImmersion p := inferInstanceAs (IsOpenImmersion (X.homOfLE h))
  let T := U.ι ⁻¹ᵁ W
  have hp : p ≫ U.ι = V.ι := Scheme.homOfLE_ι X h
  have hT : T ≤ p.opensRange := by
    intro y hy
    have hyU : U.ι.base y ∈ U := by
      have hEq : Set.range U.ι.base = (U : Set X) := Scheme.Opens.range_ι U
      exact Eq.mp (congrArg (fun S : Set X => U.ι.base y ∈ S) hEq) ⟨y, rfl⟩
    have hyV : U.ι.base y ∈ V := cut ⟨(show U.ι.base y ∈ W from hy), hyU⟩
    have hv : U.ι.base y ∈ Set.range V.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hyV
    obtain ⟨z, hz⟩ := hv
    have he : p.base z = y := by
      apply U.ι.isOpenEmbedding.injective
      rw [← Scheme.comp_base_apply, hp]
      exact hz
    exact ⟨z, he⟩
  let rt : V.ι ⁻¹ᵁ W = (p ≫ U.ι) ⁻¹ᵁ W :=
    congrArg (fun k : (V : Scheme) ⟶ X => k ⁻¹ᵁ W) hp.symm
  let retag : Γ((V : Scheme), p ⁻¹ᵁ T) ⟶ Γ((V : Scheme), V.ι ⁻¹ᵁ W) :=
    (V : Scheme).presheaf.map (eqToHom rt).op
  letI : IsIso (p.app T) := p.isIso_app T hT
  letI : IsIso retag := by
    dsimp only [retag]
    infer_instance
  let g : Γ((U : Scheme), T) ⟶ Γ((V : Scheme), V.ι ⁻¹ᵁ W) := p.app T ≫ retag
  letI : IsIso g := by
    dsimp only [g]
    infer_instance
  let q := ((nativeSameFFiniteCechStructureSlotRestriction X a).val.app (op W)).hom
  have read (x : Γ((U : Scheme), T)) : q x = g.hom x :=
    nativeActualStructureDirectImageFactorMap_read U.ι p V.ι hp W x
  have hg : Function.Bijective g.hom := ConcreteCategory.bijective_of_isIso (C := CommRingCat) g
  change Function.Bijective q
  constructor
  · intro x y hx
    exact hg.1 ((read x).symm.trans (hx.trans (read y)))
  · intro y
    obtain ⟨x, hx⟩ := hg.2 y
    exact ⟨x, (read x).trans hx⟩

theorem nativeSameFFiniteCechStructureSlotRestriction_insert_app_bijective
    (W : X.Opens) (e : Fin (nativeSameFFiniteAffineSize X))
    (he : W ≤ nativeSameFFiniteAffineOpen X e) (s : Finset (Fin (nativeSameFFiniteAffineSize X))) :
    Function.Bijective
      ((nativeSameFFiniteCechStructureSlotRestriction X (Finset.subset_insert e s)).val.app (op W)).hom := by
  apply nativeSameFFiniteCechStructureSlotRestriction_app_bijective_of_cut
  rw [nativeSameFFiniteCechStructureSlotOpen_insert]
  exact le_inf ((inf_le_left : W ⊓ nativeSameFFiniteCechStructureSlotOpen X s ≤ W).trans he) inf_le_right

#print axioms nativeSameFFiniteCechStructureSlotRestriction_app_bijective_of_cut
#print axioms nativeSameFFiniteCechStructureSlotRestriction_insert_app_bijective
end HigherReconstruction.D5ActualAffine
end
