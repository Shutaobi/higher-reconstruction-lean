import D5ActualAtlasEndGlueLinear

/-! Naturality of the glued section values supplies a genuine endomorphism
of the same module sheaf. The two-intersection argument uses actual section
restrictions throughout. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

private theorem rawAtlasRestriction_comp
    (W Z I : X.Opens) (hz : Z ≤ W) (hi : I ≤ Z) (T : X.Modules) (x : chartSections W T) :
    T.val.map (homOfLE (hi.trans hz)).op x =
      T.val.map (homOfLE hi).op (T.val.map (homOfLE hz).op x) := by
  simpa only [nativeActualSectionsRestriction_apply] using
    nativeActualSectionsRestriction_comp_apply W Z I hz hi T x

private theorem intersectRestriction_paths (W Z P : X.Opens) (hz : Z ≤ W)
    (T : X.Modules) (x : chartSections W T) :
    T.val.map (homOfLE (inf_le_left : Z ⊓ P ≤ Z)).op (T.val.map (homOfLE hz).op x) =
      T.val.map (homOfLE (inf_le_inf hz le_rfl : Z ⊓ P ≤ W ⊓ P)).op
        (T.val.map (homOfLE (inf_le_left : W ⊓ P ≤ W)).op x) :=
  (rawAtlasRestriction_comp W Z (Z ⊓ P) hz inf_le_left T x).symm.trans
    (rawAtlasRestriction_comp W (W ⊓ P) (Z ⊓ P) inf_le_left (inf_le_inf hz le_rfl) T x)

private theorem naturalAfterRestrictingToPiece
    {P : X.Opens} {T : X.Modules} (pieceEnd : AtlasLocalEnd T P)
    (F : ∀ W : X.Opens, chartSections W T → chartSections W T)
    (readback : ∀ (W : X.Opens) (x : chartSections W T),
      T.val.map (homOfLE (inf_le_left : W ⊓ P ≤ W)).op (F W x) =
        pieceEnd.on (W ⊓ P) inf_le_right (T.val.map (homOfLE (inf_le_left : W ⊓ P ≤ W)).op x))
    (W Z : X.Opens) (hz : Z ≤ W) (x : chartSections W T) :
    T.val.map (homOfLE (inf_le_left : Z ⊓ P ≤ Z)).op (F Z (T.val.map (homOfLE hz).op x)) =
      T.val.map (homOfLE (inf_le_left : Z ⊓ P ≤ Z)).op (T.val.map (homOfLE hz).op (F W x)) := by
  let r (y : chartSections W T) : chartSections Z T := T.val.map (homOfLE hz).op y
  let rZ (y : chartSections Z T) : chartSections (Z ⊓ P) T :=
    T.val.map (homOfLE (inf_le_left : Z ⊓ P ≤ Z)).op y
  let rW (y : chartSections W T) : chartSections (W ⊓ P) T :=
    T.val.map (homOfLE (inf_le_left : W ⊓ P ≤ W)).op y
  let q (y : chartSections (W ⊓ P) T) : chartSections (Z ⊓ P) T :=
    T.val.map (homOfLE (inf_le_inf hz le_rfl : Z ⊓ P ≤ W ⊓ P)).op y
  change rZ (F Z (r x)) = rZ (r (F W x))
  calc
    rZ (F Z (r x)) = pieceEnd.on (Z ⊓ P) inf_le_right (rZ (r x)) := readback Z (r x)
    _ = pieceEnd.on (Z ⊓ P) inf_le_right (q (rW x)) :=
      congrArg (pieceEnd.on (Z ⊓ P) inf_le_right) (intersectRestriction_paths W Z P hz T x)
    _ = q (pieceEnd.on (W ⊓ P) inf_le_right (rW x)) :=
      pieceEnd.natural (W ⊓ P) (Z ⊓ P) (inf_le_inf hz le_rfl) inf_le_right (rW x)
    _ = q (rW (F W x)) := congrArg q (readback W x).symm
    _ = rZ (r (F W x)) := (intersectRestriction_paths W Z P hz T (F W x)).symm

variable {U V : X.Opens} {T : X.Modules}
  (left : AtlasLocalEnd T U) (right : AtlasLocalEnd T V)
  (cover : U ⊔ V = ⊤) (agree : AtlasLocalEndsAgree left right)

theorem actualAtlasEnd_glueValue_natural (W Z : X.Opens) (hz : Z ≤ W)
    (x : chartSections W T) :
    actualAtlasEnd_glueValue left right cover agree Z (T.val.map (homOfLE hz).op x) =
      T.val.map (homOfLE hz).op (actualAtlasEnd_glueValue left right cover agree W x) := by
  refine actualSection_eq_of_twoOpenRestrictions (Z ⊓ U) (Z ⊓ V) Z inf_le_left inf_le_left
    (actualAtlasCover_inter_sup cover Z) T _ _ ?_ ?_
  · exact naturalAfterRestrictingToPiece left (actualAtlasEnd_glueValue left right cover agree)
      (fun H y => (actualAtlasEnd_glueValue_spec left right cover agree H y).1) W Z hz x
  · exact naturalAfterRestrictingToPiece right (actualAtlasEnd_glueValue left right cover agree)
      (fun H y => (actualAtlasEnd_glueValue_spec left right cover agree H y).2) W Z hz x

def actualAtlasEnd_glued : T ⟶ T where
  val :=
    { app := fun W => ModuleCat.ofHom (actualAtlasEnd_gluedLinear left right cover agree (unop W))
      naturality := by
        intro W Z f
        apply ConcreteCategory.hom_ext
        intro x
        have h := actualAtlasEnd_glueValue_natural left right cover agree (unop W) (unop Z) f.unop.le x
        have hf : (homOfLE (show unop Z ≤ unop W from f.unop.le)).op = f := Subsingleton.elim _ _
        rw [hf] at h
        exact h }

theorem actualAtlasEnd_glued_eval (W : X.Opens) (x : chartSections W T) :
    evalLinear W T (actualAtlasEnd_glued left right cover agree) x =
      actualAtlasEnd_glueValue left right cover agree W x := rfl

#print axioms actualAtlasEnd_glueValue_natural
#print axioms actualAtlasEnd_glued
#print axioms actualAtlasEnd_glued_eval

end HigherReconstruction.D5ActualAffine
end
