import D5ActualAtlasEndGlueValue
import D5ActualAtlasEndSeparated

/-! The unique genuine gluing of values of two local sheaf endomorphisms
is linear on each actual section module. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {U V : X.Opens} {T : X.Modules}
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
    · rw [(actualAtlasEnd_glueValue_spec left right cover agree W (r • x)).1]
      simp only [PresheafOfModules.map_smul, map_smul,
        (actualAtlasEnd_glueValue_spec left right cover agree W x).1]
    · rw [(actualAtlasEnd_glueValue_spec left right cover agree W (r • x)).2]
      simp only [PresheafOfModules.map_smul, map_smul,
        (actualAtlasEnd_glueValue_spec left right cover agree W x).2]

theorem actualAtlasEnd_gluedLinear_apply (W : X.Opens) (x : chartSections W T) :
    actualAtlasEnd_gluedLinear left right cover agree W x =
      actualAtlasEnd_glueValue left right cover agree W x := rfl

#print axioms actualAtlasEnd_gluedLinear
#print axioms actualAtlasEnd_gluedLinear_apply

end HigherReconstruction.D5ActualAffine
end
