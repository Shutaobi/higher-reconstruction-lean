import Mathlib.AlgebraicGeometry.Gluing

/-! Monomorphism of schemes descends from the genuine cartesian charts
of a target open cover. No pointwise-to-schematic inference. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoOverTargetCover
universe u v

theorem mono_of_pullback_openCover {X Y : Scheme.{u}} (C : Scheme.OpenCover.{v} Y) (f : X ⟶ Y)
    (T : C.I₀ → Scheme.{u}) (l : ∀ a, T a ⟶ X) (r : ∀ a, T a ⟶ C.X a)
    (h : ∀ a, IsPullback (l a) (r a) f (C.f a)) (hm : ∀ a, Mono (r a)) : Mono f := by
  constructor
  intro W α β hab
  let D : Scheme.OpenCover.{v} W := C.pullback₁ (α ≫ f)
  apply D.hom_ext
  intro a
  let z : D.X a ⟶ W := D.f a
  let q : D.X a ⟶ C.X a := C.pullbackHom (α ≫ f) a
  have hα : (z ≫ α) ≫ f = q ≫ C.f a := by
    simpa only [z, q, D, Category.assoc] using (C.pullbackHom_map (α ≫ f) a).symm
  have hβ : (z ≫ β) ≫ f = q ≫ C.f a := by
    calc
      _ = z ≫ (β ≫ f) := Category.assoc _ _ _
      _ = z ≫ (α ≫ f) := congrArg (fun k : W ⟶ Y => z ≫ k) hab.symm
      _ = (z ≫ α) ≫ f := (Category.assoc _ _ _).symm
      _ = _ := hα
  let a' := (h a).lift (z ≫ α) q hα
  let b' := (h a).lift (z ≫ β) q hβ
  have ha : a' ≫ r a = q := (h a).lift_snd _ _ _
  have hb : b' ≫ r a = q := (h a).lift_snd _ _ _
  letI := hm a
  have he : a' = b' := (cancel_mono (r a)).mp (ha.trans hb.symm)
  have hal : a' ≫ l a = z ≫ α := (h a).lift_fst _ _ _
  have hbl : b' ≫ l a = z ≫ β := (h a).lift_fst _ _ _
  exact hal.symm.trans ((congrArg (fun k : D.X a ⟶ T a => k ≫ l a) he).trans hbl)

#print axioms mono_of_pullback_openCover
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoOverTargetCover
