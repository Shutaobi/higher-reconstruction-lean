import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.CommSq

/-! Compare two given genuine ModuleCat pushouts of one and the
same span. Keep both chosen legs and read the same iso and
inverse on actual module elements. No exact or triangle claim. -/
noncomputable section
namespace HigherReconstruction
open CategoryTheory CategoryTheory.Limits

universe u
variable {R : Type u} [CommRing R] {A B J Z W : ModuleCat.{u} R}
variable {g : A ⟶ B} {j : A ⟶ J}
variable {iZ : B ⟶ Z} {bZ : J ⟶ Z} {iW : B ⟶ W} {bW : J ⟶ W}

def moduleCatSameSpanPushoutIso21
    (hZ : IsPushout g j iZ bZ) (hW : IsPushout g j iW bW) : Z ≅ W :=
  hZ.isoIsPushout _ _ hW

theorem moduleCatSameSpanPushoutIso_legs21
    (hZ : IsPushout g j iZ bZ) (hW : IsPushout g j iW bW) :
    iZ ≫ (moduleCatSameSpanPushoutIso21 hZ hW).hom = iW ∧
      bZ ≫ (moduleCatSameSpanPushoutIso21 hZ hW).hom = bW :=
  ⟨IsColimit.comp_coconePointUniqueUpToIso_hom hZ.isColimit hW.isColimit WalkingSpan.left,
    IsColimit.comp_coconePointUniqueUpToIso_hom hZ.isColimit hW.isColimit WalkingSpan.right⟩

theorem moduleCatSameSpanPushoutIso_pointwise21
    (hZ : IsPushout g j iZ bZ) (hW : IsPushout g j iW bW) :
    let e := moduleCatSameSpanPushoutIso21 hZ hW
    (∀ x, e.hom.hom (iZ.hom x) = iW.hom x) ∧
      (∀ z, e.hom.hom (bZ.hom z) = bW.hom z) ∧
      (∀ x, e.inv.hom (iW.hom x) = iZ.hom x) ∧
      (∀ z, e.inv.hom (bW.hom z) = bZ.hom z) ∧
      (∀ x, e.inv.hom (e.hom.hom x) = x) ∧
      (∀ y, e.hom.hom (e.inv.hom y) = y) := by
  let e := moduleCatSameSpanPushoutIso21 hZ hW
  have hl := (moduleCatSameSpanPushoutIso_legs21 hZ hW).1
  have hr := (moduleCatSameSpanPushoutIso_legs21 hZ hW).2
  have hi (x : B) : e.hom.hom (iZ.hom x) = iW.hom x :=
    congrArg (fun f : B ⟶ W => f.hom x) hl
  have hb (z : J) : e.hom.hom (bZ.hom z) = bW.hom z :=
    congrArg (fun f : J ⟶ W => f.hom z) hr
  have hL (x : Z) : e.inv.hom (e.hom.hom x) = x :=
    congrArg (fun f : Z ⟶ Z => f.hom x) e.hom_inv_id
  have hR (y : W) : e.hom.hom (e.inv.hom y) = y :=
    congrArg (fun f : W ⟶ W => f.hom y) e.inv_hom_id
  have hi₁ (x : B) : e.inv.hom (iW.hom x) = iZ.hom x :=
    (congrArg (fun z : W => e.inv.hom z) (hi x).symm).trans (hL (iZ.hom x))
  have hb₁ (z : J) : e.inv.hom (bW.hom z) = bZ.hom z :=
    (congrArg (fun w : W => e.inv.hom w) (hb z).symm).trans (hL (bZ.hom z))
  exact ⟨hi,hb,hi₁,hb₁,hL,hR⟩

#print axioms moduleCatSameSpanPushoutIso21
#print axioms moduleCatSameSpanPushoutIso_legs21
#print axioms moduleCatSameSpanPushoutIso_pointwise21
end HigherReconstruction
end
