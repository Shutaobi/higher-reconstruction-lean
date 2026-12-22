import D5ActualAtlasEndGlueValue
import D5ActualAtlasEndSeparated

/-! Compatible actions on every subopen of the original atlas charts
glue sections of the same given T. The cover and pairwise agreement
are on a fixed actual open of that same scheme, not necessarily the top. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v}
variable (W₀ : X.Opens) (U : I → X.Opens) (cover : W₀ ≤ ⨆ i, U i) (T : X.Modules)

include cover in
theorem nativeActualAtlas_inter_coverWithin (W : X.Opens) (hW : W ≤ W₀) : W ≤ ⨆ i, W ⊓ U i := by
  intro x hx
  have hxU : x ∈ (⨆ i, U i) := cover (hW hx)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxU
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨hx, hi⟩⟩

include cover in
theorem nativeActualSection_eq_of_atlasReadsWithin (W : X.Opens) (hW : W ≤ W₀) (x y : chartSections W T)
    (reads : ∀ i, T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op x =
      T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op y) : x = y := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨T.val.presheaf, T.isSheaf⟩
  exact F.eq_of_locally_eq' (fun i => W ⊓ U i) W (fun _ => homOfLE inf_le_left)
    (nativeActualAtlas_inter_coverWithin W₀ U cover W hW) x y reads

private theorem nativeAtlasWithinRawRestriction_comp (W V Z : X.Opens) (hV : V ≤ W) (hZ : Z ≤ V)
    (x : chartSections W T) :
    T.val.map (homOfLE (hZ.trans hV)).op x =
      T.val.map (homOfLE hZ).op (T.val.map (homOfLE hV).op x) := by
  simpa only [nativeActualSectionsRestriction_apply] using
    nativeActualSectionsRestriction_comp_apply W V Z hV hZ T x

variable (P : ∀ i, AtlasLocalEnd T (U i))
variable (agree : ∀ i j, AtlasLocalEndsAgree (P i) (P j))

include cover agree in
theorem nativeActualAtlasEnd_existsGlueValueWithin (W : X.Opens) (hW : W ≤ W₀) (x : chartSections W T) :
    ∃! y : chartSections W T, ∀ i,
      T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op y =
        (P i).on (W ⊓ U i) inf_le_right
          (T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op x) := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨T.val.presheaf, T.isSheaf⟩
  let V (i : I) : X.Opens := W ⊓ U i
  let inc (i : I) : V i ⟶ W := homOfLE inf_le_left
  let z (i : I) : F.val.obj (op (V i)) :=
    (P i).on (V i) inf_le_right (T.val.map (inc i).op x)
  have compatible : TopCat.Presheaf.IsCompatible F.val V z := by
    intro i j
    let Z : X.Opens := V i ⊓ V j
    let li : Z ≤ V i := inf_le_left
    let lj : Z ≤ V j := inf_le_right
    let hi : V i ≤ W := inf_le_left
    let hj : V j ≤ W := inf_le_left
    let xi : chartSections (V i) T := T.val.map (inc i).op x
    let xj : chartSections (V j) T := T.val.map (inc j).op x
    change T.val.map (homOfLE li).op ((P i).on (V i) inf_le_right xi) =
      T.val.map (homOfLE lj).op ((P j).on (V j) inf_le_right xj)
    rw [← (P i).natural (V i) Z li inf_le_right xi, ← (P j).natural (V j) Z lj inf_le_right xj]
    have r₁ : T.val.map (homOfLE li).op xi = T.val.map (homOfLE (li.trans hi)).op x :=
      (nativeAtlasWithinRawRestriction_comp T W (V i) Z hi li x).symm
    have r₂ : T.val.map (homOfLE lj).op xj = T.val.map (homOfLE (li.trans hi)).op x :=
      (nativeAtlasWithinRawRestriction_comp T W (V j) Z hj lj x).symm
    rw [r₁, r₂]
    exact congrArg (fun f : Module.End (chartRing Z) (chartSections Z T) =>
      f (T.val.map (homOfLE (li.trans hi)).op x))
      (agree i j Z (li.trans inf_le_right) (lj.trans inf_le_right))
  exact F.existsUnique_gluing' V W inc (nativeActualAtlas_inter_coverWithin W₀ U cover W hW) z compatible

def nativeActualAtlasEnd_glueValueWithin (W : X.Opens) (hW : W ≤ W₀) (x : chartSections W T) : chartSections W T :=
  (nativeActualAtlasEnd_existsGlueValueWithin W₀ U cover T P agree W hW x).exists.choose

theorem nativeActualAtlasEnd_glueReadsWithin (W : X.Opens) (hW : W ≤ W₀) (x : chartSections W T) (i : I) :
    T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op
        (nativeActualAtlasEnd_glueValueWithin W₀ U cover T P agree W hW x) =
      (P i).on (W ⊓ U i) inf_le_right
        (T.val.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op x) :=
  (nativeActualAtlasEnd_existsGlueValueWithin W₀ U cover T P agree W hW x).exists.choose_spec i

#print axioms nativeActualAtlas_inter_coverWithin
#print axioms nativeActualSection_eq_of_atlasReadsWithin
#print axioms nativeActualAtlasEnd_existsGlueValueWithin
#print axioms nativeActualAtlasEnd_glueReadsWithin
end HigherReconstruction.D5ActualAffine
end
