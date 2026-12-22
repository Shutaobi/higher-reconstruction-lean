import HigherReconstruction.HHBCKQuasi
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.HomCongr

/-! The actual Mathlib localization inverting the literal quasi-isomorphisms. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK
open CategoryTheory
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] {M : Model k A R} {P : DGSide M Q}

abbrev D (P : DGSide M Q) := (quasi P).Localization
abbrev L (P : DGSide M Q) : Obj P ⥤ D P := (quasi P).Q

variable {S : Type u} [AddCommGroup S] [Module k S] {U : RightAct k R S}

/-- The exact original module is marked by the image of the actual
augmentation, not a chosen equivalence between objects of a category. -/
def augmentationIso (Y : Resolution P U) (h : iSupIndep Y.dg.weight) :
    (L P).obj (resolutionObj Y h) ≅ (L P).obj (concentratedObj P U) := by
  let ε := asClass (augmentation Y h)
  letI : IsIso ((L P).map ε) :=
    MorphismProperty.Q_inverts (quasi P) ε (augmentation_quasi Y h)
  exact asIso ((L P).map ε)

@[simp] theorem augmentationIso_hom (Y : Resolution P U) (h : iSupIndep Y.dg.weight) :
    (augmentationIso Y h).hom = (L P).map (asClass (augmentation Y h)) := rfl

def additionlessLocalizedRead (Y : Resolution P U) (h : iSupIndep Y.dg.weight)
    (Z : Obj P)
    (keller : Function.Bijective (fun f : resolutionObj Y h ⟶ Z => (L P).map f)) :
    (resolutionObj Y h ⟶ Z) ≃
      ((L P).obj (concentratedObj P U) ⟶ (L P).obj Z) :=
  (Equiv.ofBijective _ keller).trans
    (CategoryTheory.Iso.homCongr (augmentationIso Y h) (Iso.refl _))

theorem localized_read_value (Y : Resolution P U) (h : iSupIndep Y.dg.weight)
    (Z : Obj P)
    (keller : Function.Bijective (fun f : resolutionObj Y h ⟶ Z => (L P).map f))
    (f : resolutionObj Y h ⟶ Z) :
    additionlessLocalizedRead Y h Z keller f =
      (augmentationIso Y h).inv ≫ (L P).map f := by
  change (augmentationIso Y h).inv ≫ (L P).map f ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem augmentation_factor (Y : Resolution P U) (h : iSupIndep Y.dg.weight)
    (Z : Obj P)
    (keller : Function.Bijective (fun f : resolutionObj Y h ⟶ Z => (L P).map f))
    (f : resolutionObj Y h ⟶ Z) :
    (L P).map (asClass (augmentation Y h)) ≫
      additionlessLocalizedRead Y h Z keller f = (L P).map f := by
  rw [localized_read_value, ← augmentationIso_hom]
  exact (augmentationIso Y h).hom_inv_id_assoc _

#print axioms augmentationIso_hom
#print axioms localized_read_value
#print axioms augmentation_factor
end HigherReconstruction.HHBarMap.LiteralK
end
