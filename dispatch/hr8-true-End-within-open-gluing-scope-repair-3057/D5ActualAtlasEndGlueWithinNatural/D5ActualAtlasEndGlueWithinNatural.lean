import D5ActualAtlasEndGlueWithinLinear

/-! Naturality of the actual finite-atlas gluing, keeping the
restriction of the given sheaf on both paths. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v}
variable (W₀ : X.Opens) (U : I → X.Opens) (cover : W₀ ≤ ⨆ i, U i) (T : X.Modules)
variable (P : ∀ i, AtlasLocalEnd T (U i))
variable (agree : ∀ i j, AtlasLocalEndsAgree (P i) (P j))

private theorem nativeActualAtlasWithin_face_paths
    (W Z Q : X.Opens) (hz : Z ≤ W) (x : chartSections W T) :
    T.val.map (homOfLE (inf_le_left : Z ⊓ Q ≤ Z)).op (T.val.map (homOfLE hz).op x) =
      T.val.map (homOfLE (inf_le_inf hz le_rfl : Z ⊓ Q ≤ W ⊓ Q)).op
        (T.val.map (homOfLE (inf_le_left : W ⊓ Q ≤ W)).op x) := by
  have l := nativeActualSectionsRestriction_comp_apply W Z (Z ⊓ Q) hz inf_le_left T x
  have r := nativeActualSectionsRestriction_comp_apply W (W ⊓ Q) (Z ⊓ Q)
    inf_le_left (inf_le_inf hz le_rfl) T x
  simpa only [nativeActualSectionsRestriction_apply] using l.symm.trans r

theorem nativeActualAtlasEnd_glueWithinNatural
    (W Z : X.Opens) (hz : Z ≤ W) (hw : W ≤ W₀) (x : chartSections W T) :
    nativeActualAtlasEnd_glueValueWithin W₀ U cover T P agree Z (hz.trans hw) (T.val.map (homOfLE hz).op x) =
      T.val.map (homOfLE hz).op (nativeActualAtlasEnd_glueValueWithin W₀ U cover T P agree W hw x) := by
  apply nativeActualSection_eq_of_atlasReadsWithin W₀ U cover T Z (hz.trans hw)
  intro i
  let F := nativeActualAtlasEnd_glueValueWithin W₀ U cover T P agree
  let rwz (y : chartSections W T) : chartSections Z T := T.val.map (homOfLE hz).op y
  let rz (y : chartSections Z T) : chartSections (Z ⊓ U i) T :=
    T.val.map (homOfLE (inf_le_left : Z ⊓ U i ≤ Z)).op y
  let rw (y : chartSections W T) : chartSections (W ⊓ U i) T :=
    T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op y
  let q (y : chartSections (W ⊓ U i) T) : chartSections (Z ⊓ U i) T :=
    T.val.map (homOfLE (inf_le_inf hz le_rfl : Z ⊓ U i ≤ W ⊓ U i)).op y
  change rz (F Z (hz.trans hw) (rwz x)) = rz (rwz (F W hw x))
  calc
    _ = (P i).on (Z ⊓ U i) inf_le_right (rz (rwz x)) :=
      nativeActualAtlasEnd_glueReadsWithin W₀ U cover T P agree Z (hz.trans hw) (rwz x) i
    _ = (P i).on (Z ⊓ U i) inf_le_right (q (rw x)) :=
      congrArg ((P i).on (Z ⊓ U i) inf_le_right) (nativeActualAtlasWithin_face_paths T W Z (U i) hz x)
    _ = q ((P i).on (W ⊓ U i) inf_le_right (rw x)) :=
      (P i).natural (W ⊓ U i) (Z ⊓ U i) (inf_le_inf hz le_rfl) inf_le_right (rw x)
    _ = q (rw (F W hw x)) :=
      congrArg q (nativeActualAtlasEnd_glueReadsWithin W₀ U cover T P agree W hw x i).symm
    _ = _ := (nativeActualAtlasWithin_face_paths T W Z (U i) hz (F W hw x)).symm

def nativeActualAtlasEnd_gluedWithin : AtlasLocalEnd T W₀ where
  on W hW := nativeActualAtlasEnd_glueWithinLinear W₀ U cover T P agree W hW
  natural W Z hz hW x := nativeActualAtlasEnd_glueWithinNatural W₀ U cover T P agree W Z hz hW x

theorem nativeActualAtlasEnd_gluedWithin_restrict
    (i : I) (W : X.Opens) (hW : W ≤ W₀) (h : W ≤ U i) (x : chartSections W T) :
    (nativeActualAtlasEnd_gluedWithin W₀ U cover T P agree).on W hW x = (P i).on W h x := by
  have hc : W ≤ (W ⊓ U i) ⊔ (W ⊓ U i) := (le_inf le_rfl h).trans le_sup_left
  have read : T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op
        ((nativeActualAtlasEnd_gluedWithin W₀ U cover T P agree).on W hW x) =
      T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op ((P i).on W h x) :=
    (nativeActualAtlasEnd_glueReadsWithin W₀ U cover T P agree W hW x i).trans
      ((P i).natural W (W ⊓ U i) inf_le_left h x)
  exact actualSection_eq_of_twoOpenRestrictions (W ⊓ U i) (W ⊓ U i) W
    inf_le_left inf_le_left hc T _ _ read read

#print axioms nativeActualAtlasEnd_glueWithinNatural
#print axioms nativeActualAtlasEnd_gluedWithin
#print axioms nativeActualAtlasEnd_gluedWithin_restrict
end HigherReconstruction.D5ActualAffine
end
