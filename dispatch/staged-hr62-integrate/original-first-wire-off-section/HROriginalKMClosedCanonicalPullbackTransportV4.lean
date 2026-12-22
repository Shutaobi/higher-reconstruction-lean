import HROriginalKMStalkSurjectiveOverTargetCover

/-! A local closed map and its stalk surjections can be read on
the canonical pullback of the exact same Scheme arrows. The
empty-open case is handled separately without fabricating an
affine chart. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMClosedOverTargetCover
universe u v

private theorem closedIsoStalk_surjective {A B : CommRingCat.{u}} (f : A ⟶ B) [IsIso f] :
    Function.Surjective f.hom := by
  intro x
  refine ⟨inv f x,?_⟩
  rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]

theorem closedAndStalk_precomposeIso {A B C : Scheme.{u}} (e : A ⟶ B) [IsIso e] (f : B ⟶ C)
    (h : Topology.IsClosedEmbedding f.base ∧ ∀ x, Function.Surjective (f.stalkMap x).hom) :
    Topology.IsClosedEmbedding (e ≫ f).base ∧ ∀ x, Function.Surjective ((e ≫ f).stalkMap x).hom := by
  have he : Topology.IsClosedEmbedding e.base :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap e.continuous
      e.homeomorph.injective e.homeomorph.isClosedMap
  refine ⟨h.1.comp he,?_⟩
  intro x
  letI : IsOpenImmersion e := inferInstance
  let m := e.toLRSHom.stalkMap x
  letI : IsIso m := LocallyRingedSpace.IsOpenImmersion.stalk_iso e.toLRSHom x
  change Function.Surjective ((e.toLRSHom ≫ f.toLRSHom).stalkMap x).hom
  rw [LocallyRingedSpace.stalkMap_comp]
  exact (closedIsoStalk_surjective m).comp (h.2 (e.base x))

theorem canonicalPullback_closed_read {A B C T : Scheme.{u}} {f : A ⟶ C} {g : B ⟶ C}
    [IsOpenImmersion g] {l : T ⟶ A} {m : T ⟶ B} (h : IsPullback l m f g)
    (hm : Topology.IsClosedEmbedding m.base ∧ ∀ x, Function.Surjective (m.stalkMap x).hom) :
    Topology.IsClosedEmbedding (pullback.snd f g).base ∧
      ∀ x, Function.Surjective ((pullback.snd f g).stalkMap x).hom := by
  let e := h.isoPullback
  have eRead : e.inv ≫ m = pullback.snd f g := h.isoPullback_inv_snd
  rw [← eRead]
  exact closedAndStalk_precomposeIso e.inv m hm

theorem canonicalPullback_closed_empty {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C)
    [IsOpenImmersion g] (h : f.base ⁻¹' Set.range g.base = ∅) :
    Topology.IsClosedEmbedding (pullback.snd f g).base ∧
      ∀ x, Function.Surjective ((pullback.snd f g).stalkMap x).hom := by
  have hz (x : (pullback f g : Scheme.{u})) : False := by
    have hx : (pullback.fst f g).base x ∈ Set.range (pullback.fst f g).base := ⟨x,rfl⟩
    rw [IsOpenImmersion.range_pullback_fst_of_right g f] at hx
    change (pullback.fst f g : pullback f g ⟶ A).base x ∈ f.base ⁻¹' Set.range g.base at hx
    rw [h] at hx
    exact hx
  refine ⟨Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (pullback.snd f g).continuous
      (fun x => (hz x).elim) ?_, fun x => (hz x).elim⟩
  intro U hU
  have h₀ : (pullback.snd f g).base '' U = ∅ := by
    ext x
    exact ⟨fun ⟨y,_,_⟩ => (hz y).elim, fun h => h.elim⟩
  rw [h₀]
  exact isClosed_empty

def canonicalClosedCoverData {X Y : Scheme.{u}} (C : Scheme.OpenCover.{v} Y) (f : X ⟶ Y) : Data C f where
  localSource a := pullback f (C.f a)
  intoSource a := pullback.fst f (C.f a)
  intoTarget a := pullback.snd f (C.f a)
  chart_pullback a := IsPullback.of_hasPullback f (C.f a)

#print axioms canonicalPullback_closed_read
#print axioms canonicalPullback_closed_empty
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMClosedOverTargetCover
