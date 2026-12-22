import D5ActualAtlasSectionsRestriction
import D5ActualAtlasSectionsGluing

/-! Input for genuine End gluing: the two local morphisms act on every
open of the given sheaf and commute with its actual restrictions. Their
agreement is on the same intersection, not just on two vector spaces. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

structure AtlasLocalEnd (T : X.Modules) (U : X.Opens) where
  on (W : X.Opens) (hw : W ≤ U) : Module.End (chartRing W) (chartSections W T)
  natural (W Z : X.Opens) (hz : Z ≤ W) (hw : W ≤ U) (x : chartSections W T) :
    on Z (hz.trans hw) (T.val.map (homOfLE hz).op x) =
      T.val.map (homOfLE hz).op (on W hw x)

def AtlasLocalEndsAgree {U V : X.Opens} {T : X.Modules}
    (left : AtlasLocalEnd T U) (right : AtlasLocalEnd T V) : Prop :=
  ∀ (W : X.Opens) (hu : W ≤ U) (hv : W ≤ V), left.on W hu = right.on W hv

theorem actualAtlasCover_inter_sup {U V : X.Opens} (cover : U ⊔ V = ⊤)
    (W : X.Opens) : W ≤ (W ⊓ U) ⊔ (W ⊓ V) := by
  rw [← inf_sup_left, cover, inf_top_eq]

private theorem rawSectionRestriction_comp
    (U V W : X.Opens) (hv : V ≤ U) (hw : W ≤ V) (T : X.Modules) (x : chartSections U T) :
    T.val.map (homOfLE (hw.trans hv)).op x =
      T.val.map (homOfLE hw).op (T.val.map (homOfLE hv).op x) := by
  simpa only [nativeActualSectionsRestriction_apply] using
    nativeActualSectionsRestriction_comp_apply U V W hv hw T x

variable {U V : X.Opens} {T : X.Modules}
  (left : AtlasLocalEnd T U) (right : AtlasLocalEnd T V)

def AtlasEndSectionReadback (W : X.Opens) (x y : chartSections W T) : Prop :=
  (T.val.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op y =
    left.on (W ⊓ U) inf_le_right (T.val.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op x)) ∧
  (T.val.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op y =
    right.on (W ⊓ V) inf_le_right (T.val.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op x))

theorem actualAtlasEnd_existsGlueValue (cover : U ⊔ V = ⊤)
    (agree : AtlasLocalEndsAgree left right) (W : X.Opens) (x : chartSections W T) :
    ∃! y : chartSections W T, AtlasEndSectionReadback left right W x y := by
  let L := W ⊓ U
  let R := W ⊓ V
  let I := L ⊓ R
  have hLW : L ≤ W := inf_le_left
  have hRW : R ≤ W := inf_le_left
  have hLU : L ≤ U := inf_le_right
  have hRV : R ≤ V := inf_le_right
  have hIL : I ≤ L := inf_le_left
  have hIR : I ≤ R := inf_le_right
  let xL : chartSections L T := T.val.map (homOfLE hLW).op x
  let xR : chartSections R T := T.val.map (homOfLE hRW).op x
  have hcompat : T.val.map (homOfLE hIL).op (left.on L hLU xL) =
      T.val.map (homOfLE hIR).op (right.on R hRV xR) := by
    rw [← left.natural L I hIL hLU xL, ← right.natural R I hIR hRV xR]
    have h₁ : T.val.map (homOfLE hIL).op xL =
        T.val.map (homOfLE (hIL.trans hLW)).op x :=
      (rawSectionRestriction_comp W L I hLW hIL T x).symm
    have h₂ : T.val.map (homOfLE hIR).op xR =
        T.val.map (homOfLE (hIL.trans hLW)).op x :=
      (rawSectionRestriction_comp W R I hRW hIR T x).symm
    rw [h₁, h₂]
    apply congrArg (fun f : Module.End (chartRing I) (chartSections I T) =>
      f (T.val.map (homOfLE (hIL.trans hLW)).op x))
    exact agree I (hIL.trans hLU) (hIR.trans hRV)
  exact actualSection_existsUnique_of_twoOpenRestrictions L R W hLW hRW
    (actualAtlasCover_inter_sup cover W) T (left.on L hLU xL) (right.on R hRV xR) hcompat

def actualAtlasEnd_glueValue (cover : U ⊔ V = ⊤) (agree : AtlasLocalEndsAgree left right)
    (W : X.Opens) (x : chartSections W T) : chartSections W T :=
  Classical.choose (actualAtlasEnd_existsGlueValue left right cover agree W x).exists

theorem actualAtlasEnd_glueValue_spec (cover : U ⊔ V = ⊤) (agree : AtlasLocalEndsAgree left right)
    (W : X.Opens) (x : chartSections W T) :
    AtlasEndSectionReadback left right W x (actualAtlasEnd_glueValue left right cover agree W x) :=
  Classical.choose_spec (actualAtlasEnd_existsGlueValue left right cover agree W x).exists

#print axioms actualAtlasEnd_existsGlueValue
#print axioms actualAtlasEnd_glueValue_spec

end HigherReconstruction.D5ActualAffine
end
