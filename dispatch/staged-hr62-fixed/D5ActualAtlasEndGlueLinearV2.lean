import D5ActualAtlasEndGlueValue
import D5ActualAtlasEndSeparated

/-! The unique genuine gluing of values of two local sheaf endomorphisms
is linear on each actual section module. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

private theorem piece_readback_smul {T : X.Modules} {W P : X.Opens} (h : P ≤ W)
    (localEnd : Module.End (chartRing P) (chartSections P T))
    (F : chartSections W T → chartSections W T)
    (readback : ∀ y, T.val.map (homOfLE h).op (F y) = localEnd (T.val.map (homOfLE h).op y))
    (r : chartRing W) (x : chartSections W T) :
    T.val.map (homOfLE h).op (F (r • x)) = T.val.map (homOfLE h).op (r • F x) := by
  let i : op W ⟶ op P := (homOfLE h).op
  let s : chartRing P := X.ringCatSheaf.val.map i r
  change T.val.map i (F (r • x)) = T.val.map i (r • F x)
  calc
    T.val.map i (F (r • x)) = localEnd (T.val.map i (r • x)) := readback (r • x)
    _ = localEnd (s • T.val.map i x) := congrArg localEnd (T.val.map_smul i r x)
    _ = s • localEnd (T.val.map i x) := localEnd.map_smul s (T.val.map i x)
    _ = s • T.val.map i (F x) := congrArg (fun z : chartSections P T => s • z) (readback x).symm
    _ = T.val.map i (r • F x) := (T.val.map_smul i r (F x)).symm

variable {U V : X.Opens} {T : X.Modules}
  (left : AtlasLocalEnd T U) (right : AtlasLocalEnd T V)
  (cover : U ⊔ V = ⊤) (agree : AtlasLocalEndsAgree left right)

def actualAtlasEnd_gluedLinear (W : X.Opens) : Module.End (chartRing W) (chartSections W T) where
  toFun := actualAtlasEnd_glueValue left right cover agree W
  map_add' x y := by
    refine actualSection_eq_of_twoOpenRestrictions (W ⊓ U) (W ⊓ V) W inf_le_left inf_le_left
      (actualAtlasCover_inter_sup cover W) T _ _ ?_ ?_
    · simp only [map_add, (actualAtlasEnd_glueValue_spec left right cover agree W (x+y)).1,
        (actualAtlasEnd_glueValue_spec left right cover agree W x).1,
        (actualAtlasEnd_glueValue_spec left right cover agree W y).1]
    · simp only [map_add, (actualAtlasEnd_glueValue_spec left right cover agree W (x+y)).2,
        (actualAtlasEnd_glueValue_spec left right cover agree W x).2,
        (actualAtlasEnd_glueValue_spec left right cover agree W y).2]
  map_smul' r x := by
    change actualAtlasEnd_glueValue left right cover agree W (r • x) =
      r • actualAtlasEnd_glueValue left right cover agree W x
    refine actualSection_eq_of_twoOpenRestrictions (W ⊓ U) (W ⊓ V) W inf_le_left inf_le_left
      (actualAtlasCover_inter_sup cover W) T _ _ ?_ ?_
    · exact piece_readback_smul inf_le_left (left.on (W ⊓ U) inf_le_right)
        (actualAtlasEnd_glueValue left right cover agree W)
        (fun y => (actualAtlasEnd_glueValue_spec left right cover agree W y).1) r x
    · exact piece_readback_smul inf_le_left (right.on (W ⊓ V) inf_le_right)
        (actualAtlasEnd_glueValue left right cover agree W)
        (fun y => (actualAtlasEnd_glueValue_spec left right cover agree W y).2) r x

theorem actualAtlasEnd_gluedLinear_apply (W : X.Opens) (x : chartSections W T) :
    actualAtlasEnd_gluedLinear left right cover agree W x =
      actualAtlasEnd_glueValue left right cover agree W x := rfl

#print axioms actualAtlasEnd_gluedLinear
#print axioms actualAtlasEnd_gluedLinear_apply

end HigherReconstruction.D5ActualAffine
end
