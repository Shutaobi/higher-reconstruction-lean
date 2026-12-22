import Mathlib.CategoryTheory.Preadditive.Basic

/-! Compare two actual split pairs by their two marked summands.
The middle comparison is the explicit diagonal block map; the
inclusion and retraction equations are proved, not assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]

structure OriginalSplitPair31 (A B X : C) where
  i : A ⟶ X
  j : B ⟶ X
  p : X ⟶ A
  q : X ⟶ B
  ip : i ≫ p = 𝟙 A
  jq : j ≫ q = 𝟙 B
  iq : i ≫ q = 0
  jp : j ≫ p = 0
  id_read : p ≫ i + q ≫ j = 𝟙 X

namespace OriginalSplitPair31
variable {A B X A' B' X' W : C}
variable (S : OriginalSplitPair31 A B X) (T : OriginalSplitPair31 A' B' X')

theorem out_ext31 {f g : W ⟶ X} (hp : f ≫ S.p = g ≫ S.p) (hq : f ≫ S.q = g ≫ S.q) :
    f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← S.id_read, Preadditive.comp_add, Preadditive.comp_add]
  rw [← Category.assoc f S.p S.i, ← Category.assoc g S.p S.i, ← Category.assoc f S.q S.j,
    ← Category.assoc g S.q S.j,hp,hq]

def middleHom31 (a : A ⟶ A') (b : B ⟶ B') : X ⟶ X' :=
  S.p ≫ a ≫ T.i + S.q ≫ b ≫ T.j

theorem middleHom31_p (a : A ⟶ A') (b : B ⟶ B') :
    S.middleHom31 T a b ≫ T.p = S.p ≫ a := by
  simp only [middleHom31,Preadditive.add_comp,Category.assoc,T.ip,T.jp,Category.comp_id,
    Preadditive.comp_zero,add_zero]

theorem middleHom31_q (a : A ⟶ A') (b : B ⟶ B') :
    S.middleHom31 T a b ≫ T.q = S.q ≫ b := by
  simp only [middleHom31,Preadditive.add_comp,Category.assoc,T.iq,T.jq,Category.comp_id,
    Preadditive.comp_zero,zero_add]

theorem middleHom31_i (a : A ⟶ A') (b : B ⟶ B') :
    S.i ≫ S.middleHom31 T a b = a ≫ T.i := by
  rw [middleHom31,Preadditive.comp_add,← Category.assoc S.i S.p,← Category.assoc S.i S.q,
    S.ip,S.iq,Category.id_comp,Preadditive.zero_comp,add_zero]

theorem middleHom31_j (a : A ⟶ A') (b : B ⟶ B') :
    S.j ≫ S.middleHom31 T a b = b ≫ T.j := by
  rw [middleHom31,Preadditive.comp_add,← Category.assoc S.j S.p,← Category.assoc S.j S.q,
    S.jp,S.jq,Category.id_comp,Preadditive.zero_comp,zero_add]

def middleIso31 (a : A ≅ A') (b : B ≅ B') : X ≅ X' where
  hom := S.middleHom31 T a.hom b.hom
  inv := T.middleHom31 S a.inv b.inv
  hom_inv_id := by
    apply S.out_ext31
    · rw [Category.assoc,T.middleHom31_p,← Category.assoc,S.middleHom31_p,
        Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp]
    · rw [Category.assoc,T.middleHom31_q,← Category.assoc,S.middleHom31_q,
        Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp]
  inv_hom_id := by
    apply T.out_ext31
    · rw [Category.assoc,S.middleHom31_p,← Category.assoc,T.middleHom31_p,
        Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.id_comp]
    · rw [Category.assoc,S.middleHom31_q,← Category.assoc,T.middleHom31_q,
        Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.id_comp]

#print axioms OriginalSplitPair31.out_ext31
#print axioms OriginalSplitPair31.middleHom31_p
#print axioms OriginalSplitPair31.middleHom31_q
#print axioms OriginalSplitPair31.middleHom31_i
#print axioms OriginalSplitPair31.middleHom31_j
#print axioms OriginalSplitPair31.middleIso31
end OriginalSplitPair31
end HigherReconstruction.PointRecovery.Morita
end
