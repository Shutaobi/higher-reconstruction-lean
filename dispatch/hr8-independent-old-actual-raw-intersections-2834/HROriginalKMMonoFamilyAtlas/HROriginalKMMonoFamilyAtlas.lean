import Mathlib.AlgebraicGeometry.Gluing

/-! A family of schemes mapping monomorphically to a common witness,
with independently specified exact intersection schemes. This is
not an open cover of that witness: the family may consist of closed
subschemes of opens. The intersection projections are genuine opens. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoFamilyAtlas
universe u v

structure MonoFamilyAtlas (I : Type v) (A : Scheme.{u}) where
  U : I → Scheme.{u}
  leg : ∀ a, U a ⟶ A
  leg_mono : ∀ a, Mono (leg a)
  V : I → I → Scheme.{u}
  left : ∀ a b, V a b ⟶ U a
  right : ∀ a b, V a b ⟶ U b
  pair : ∀ a b, IsPullback (left a b) (right a b) (leg a) (leg b)
  left_open : ∀ a b, IsOpenImmersion (left a b)

variable {I : Type v} {A : Scheme.{u}} (D : MonoFamilyAtlas I A)

def MonoFamilyAtlas.swap (a b : I) : D.V a b ⟶ D.V b a :=
  (D.pair b a).lift (D.right a b) (D.left a b) (D.pair a b).w.symm

theorem MonoFamilyAtlas.swap_left (a b : I) : D.swap a b ≫ D.left b a = D.right a b :=
  (D.pair b a).lift_fst _ _ _

theorem MonoFamilyAtlas.swap_right (a b : I) : D.swap a b ≫ D.right b a = D.left a b :=
  (D.pair b a).lift_snd _ _ _

private theorem monoFamily_self_legs (a : I) : D.left a a = D.right a a := by
  letI := D.leg_mono a
  exact (cancel_mono (D.leg a)).mp (D.pair a a).w

theorem MonoFamilyAtlas.swap_self (a : I) : D.swap a a = 𝟙 _ := by
  apply (D.pair a a).hom_ext
  · rw [D.swap_left, Category.id_comp]
    exact (monoFamily_self_legs D a).symm
  · rw [D.swap_right, Category.id_comp]
    exact monoFamily_self_legs D a

theorem MonoFamilyAtlas.left_self_iso (a : I) : IsIso (D.left a a) := by
  let b := (D.pair a a).lift (𝟙 (D.U a)) (𝟙 (D.U a)) rfl
  have hb : b ≫ D.left a a = 𝟙 _ := (D.pair a a).lift_fst _ _ _
  have hc : b ≫ D.right a a = 𝟙 _ := (D.pair a a).lift_snd _ _ _
  have hcomp : D.left a a ≫ b = 𝟙 _ := by
    apply (D.pair a a).hom_ext
    · rw [Category.assoc, hb, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hc, Category.comp_id, Category.id_comp]
      exact monoFamily_self_legs D a
  let e : D.V a a ≅ D.U a := ⟨D.left a a, b, hcomp, hb⟩
  change IsIso e.hom
  infer_instance

#print axioms MonoFamilyAtlas.swap_self
#print axioms MonoFamilyAtlas.left_self_iso
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMonoFamilyAtlas
