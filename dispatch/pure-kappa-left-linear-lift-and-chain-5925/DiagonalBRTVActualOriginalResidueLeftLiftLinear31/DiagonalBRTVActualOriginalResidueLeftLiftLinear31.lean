import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftHomLift31
import HigherReconstruction.DiagonalWalkTableHomLiftActualCochain31

/-! Degreewise linearity of the actual Hom up on the old κ
singleton only, with no comparison data postulated. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)

abbrev originalResidueLeftUpTable31 : Table.{u,u,0} k Unit :=
  Table.single (S.supported.dg.atLabel (originalResidueInSupport31 S))
local notation "B" => originalResidueLeftUpTable31 S

def originalResidueLeftUpLinear31 (r : ℤ) :
    multilinearTerms31 (B) r →ₗ[k] multilinearTerms31 (liftTable (B)) r where
  toFun := homLiftActualWalkCochain31 (B)
  map_add' f g := by
    apply Subtype.ext
    funext x y w
    let e := (congrArg (fun i : ℤ => i+r) (homLiftWalkDown_deg31 (B) w))
    let T := (componentEquiv ((B).hom x y) (w.deg+r)).toLinearMap.comp
      (rawCoeffEval31 (homLiftWalkDown31 (B) w) e)
    change T ((f+g).val) = T f.val + T g.val
    exact map_add T f.val g.val
  map_smul' c f := by
    apply Subtype.ext
    funext x y w
    let e := (congrArg (fun i : ℤ => i+r) (homLiftWalkDown_deg31 (B) w))
    let T := (componentEquiv ((B).hom x y) (w.deg+r)).toLinearMap.comp
      (rawCoeffEval31 (homLiftWalkDown31 (B) w) e)
    change T ((c • f).val) = c • T f.val
    exact map_smul T c f.val

#print axioms originalResidueLeftUpLinear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
