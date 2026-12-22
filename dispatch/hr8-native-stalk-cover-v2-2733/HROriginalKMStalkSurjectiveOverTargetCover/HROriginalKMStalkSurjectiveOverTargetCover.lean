import HROriginalKMClosedOverTargetCover

/-! Stalk-local condition on a map whose actual pullbacks along the
same target open cover have surjective stalk maps. Isomorphisms
of the open inclusions conjugate the local stalk read; this does
not presume the ambient Scheme module for closed immersions. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMClosedOverTargetCover
universe u v

variable {X Y : Scheme.{u}} {C : Scheme.OpenCover.{v} Y} {f : X ⟶ Y} (D : Data C f)

private theorem homSurjective_of_iso {A B : CommRingCat.{u}} (m : A ⟶ B) [IsIso m] :
    Function.Surjective m.hom := by
  intro y
  refine ⟨inv m y, ?_⟩
  rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]

private theorem homInjective_of_iso {A B : CommRingCat.{u}} (m : A ⟶ B) [IsIso m] :
    Function.Injective m.hom := by
  intro x y h
  have hh := congrArg (fun z : B => inv m z) h
  simpa only [← CommRingCat.comp_apply, IsIso.hom_inv_id, CommRingCat.id_apply] using hh

private theorem actualPullbackSource_open (a : C.I₀) : IsOpenImmersion (D.intoSource a) := by
  rw [← (D.chart_pullback a).isoPullback_hom_fst]
  infer_instance

theorem Data.global_stalk_surj
    (localStalk : ∀ (a : C.I₀) (z : D.localSource a), Function.Surjective ((D.intoTarget a).stalkMap z).hom)
    (x : X) : Function.Surjective (f.stalkMap x).hom := by
  obtain ⟨a, p, hp⟩ := C.exists_eq (f.base x)
  obtain ⟨z, hz, _⟩ := D.lift_point a x p hp
  rw [← hz]
  let i := D.intoSource a
  let j := D.intoTarget a
  let k := C.f a
  letI : IsOpenImmersion i := actualPullbackSource_open D a
  letI : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion (C.f a))
  let l := i.toLRSHom.stalkMap z
  let m := k.toLRSHom.stalkMap (j.base z)
  letI : IsIso l := LocallyRingedSpace.IsOpenImmersion.stalk_iso i.toLRSHom z
  letI : IsIso m := LocallyRingedSpace.IsOpenImmersion.stalk_iso k.toLRSHom (j.base z)
  have h₀ : Function.Surjective ((j ≫ k).toLRSHom.stalkMap z).hom := by
    change Function.Surjective ((j.toLRSHom ≫ k.toLRSHom).stalkMap z).hom
    rw [LocallyRingedSpace.stalkMap_comp]
    exact (localStalk a z).comp (homSurjective_of_iso m)
  have h₁ : Function.Surjective ((i ≫ f).toLRSHom.stalkMap z).hom := by
    change Function.Surjective ((D.intoSource a ≫ f).toLRSHom.stalkMap z).hom
    rw [(D.chart_pullback a).w]
    exact h₀
  have hs : Function.Surjective ((f.toLRSHom.stalkMap (i.base z)) ≫ l).hom := by
    exact (LocallyRingedSpace.stalkMap_comp i.toLRSHom f.toLRSHom z) ▸ h₁
  intro y
  obtain ⟨w, hw⟩ := hs (l.hom y)
  refine ⟨w, (homInjective_of_iso l) ?_⟩
  exact hw

#print axioms Data.global_stalk_surj

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMClosedOverTargetCover
