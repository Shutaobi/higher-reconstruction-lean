import D5ActualFiniteAtlasEndGlueLinear

/-! Naturality of the actual finite-atlas gluing, keeping the
restriction of the given sheaf on both paths. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v}
variable (U : I → X.Opens) (cover : (⨆ i, U i) = ⊤) (T : X.Modules)
variable (P : ∀ i, AtlasLocalEnd T (U i))
variable (agree : ∀ i j, AtlasLocalEndsAgree (P i) (P j))

private theorem nativeActualAtlas_face_paths
    (W Z Q : X.Opens) (hz : Z ≤ W) (x : chartSections W T) :
    T.val.map (homOfLE (inf_le_left : Z ⊓ Q ≤ Z)).op (T.val.map (homOfLE hz).op x) =
      T.val.map (homOfLE (inf_le_inf hz le_rfl : Z ⊓ Q ≤ W ⊓ Q)).op
        (T.val.map (homOfLE (inf_le_left : W ⊓ Q ≤ W)).op x) := by
  have l := nativeActualSectionsRestriction_comp_apply W Z (Z ⊓ Q) hz inf_le_left T x
  have r := nativeActualSectionsRestriction_comp_apply W (W ⊓ Q) (Z ⊓ Q)
    inf_le_left (inf_le_inf hz le_rfl) T x
  simpa only [nativeActualSectionsRestriction_apply] using l.symm.trans r

theorem nativeActualAtlasEnd_glueValue_natural
    (W Z : X.Opens) (hz : Z ≤ W) (x : chartSections W T) :
    nativeActualAtlasEnd_glueValue U cover T P agree Z (T.val.map (homOfLE hz).op x) =
      T.val.map (homOfLE hz).op (nativeActualAtlasEnd_glueValue U cover T P agree W x) := by
  apply nativeActualSection_eq_of_atlasReads U cover T Z
  intro i
  let F := nativeActualAtlasEnd_glueValue U cover T P agree
  let rwz (y : chartSections W T) : chartSections Z T := T.val.map (homOfLE hz).op y
  let rz (y : chartSections Z T) : chartSections (Z ⊓ U i) T :=
    T.val.map (homOfLE (inf_le_left : Z ⊓ U i ≤ Z)).op y
  let rw (y : chartSections W T) : chartSections (W ⊓ U i) T :=
    T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op y
  let q (y : chartSections (W ⊓ U i) T) : chartSections (Z ⊓ U i) T :=
    T.val.map (homOfLE (inf_le_inf hz le_rfl : Z ⊓ U i ≤ W ⊓ U i)).op y
  change rz (F Z (rwz x)) = rz (rwz (F W x))
  calc
    _ = (P i).on (Z ⊓ U i) inf_le_right (rz (rwz x)) :=
      nativeActualAtlasEnd_glueValue_reads U cover T P agree Z (rwz x) i
    _ = (P i).on (Z ⊓ U i) inf_le_right (q (rw x)) :=
      congrArg ((P i).on (Z ⊓ U i) inf_le_right) (nativeActualAtlas_face_paths T W Z (U i) hz x)
    _ = q ((P i).on (W ⊓ U i) inf_le_right (rw x)) :=
      (P i).natural (W ⊓ U i) (Z ⊓ U i) (inf_le_inf hz le_rfl) inf_le_right (rw x)
    _ = q (rw (F W x)) :=
      congrArg q (nativeActualAtlasEnd_glueValue_reads U cover T P agree W x i).symm
    _ = _ := (nativeActualAtlas_face_paths T W Z (U i) hz (F W x)).symm

def nativeActualAtlasEnd_gluedSheaf : T ⟶ T where
  val :=
    { app := fun W => ModuleCat.ofHom (nativeActualAtlasEnd_glueLinear U cover T P agree (unop W))
      naturality := by
        intro W Z f
        apply ConcreteCategory.hom_ext
        intro x
        have h := nativeActualAtlasEnd_glueValue_natural U cover T P agree
          (unop W) (unop Z) f.unop.le x
        have hf : (homOfLE (show unop Z ≤ unop W from f.unop.le)).op = f :=
          Subsingleton.elim _ _
        rw [hf] at h
        exact h }

theorem nativeActualAtlasEnd_gluedSheaf_eval (W : X.Opens) (x : chartSections W T) :
    evalLinear W T (nativeActualAtlasEnd_gluedSheaf U cover T P agree) x =
      nativeActualAtlasEnd_glueValue U cover T P agree W x := rfl

#print axioms nativeActualAtlasEnd_glueValue_natural
#print axioms nativeActualAtlasEnd_gluedSheaf
#print axioms nativeActualAtlasEnd_gluedSheaf_eval
end HigherReconstruction.D5ActualAffine
end
