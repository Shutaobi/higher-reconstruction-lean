import HigherReconstruction.DiagonalBRTVResidueLiteralKellerGraph31
import HigherReconstruction.DiagonalWalkTableHomLiftActualCochain31

/-! The existing Hom-up is linear in the choice of cochain on
the whole original κ graph. The proof tests each literal word.
This does not lift the graph cochain carrier a second time or
make an assertion about a quasi-isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R)
local notation "G" => originalResidueGraph31 S

def originalResidueGraphUpLinear31 (r : ℤ) :
    multilinearTerms31 (G) r →ₗ[k] multilinearTerms31 (liftTable (G)) r where
  toFun := homLiftActualWalkCochain31 (G)
  map_add' f g := by
    apply Subtype.ext
    funext x y w
    let e := congrArg (fun i : ℤ => i+r) (homLiftWalkDown_deg31 (G) w)
    let T := (componentEquiv ((G).hom x y) (w.deg+r)).toLinearMap.comp
      (rawCoeffEval31 (homLiftWalkDown31 (G) w) e)
    change T ((f+g).val) = T f.val + T g.val
    exact map_add T f.val g.val
  map_smul' c f := by
    apply Subtype.ext
    funext x y w
    let e := congrArg (fun i : ℤ => i+r) (homLiftWalkDown_deg31 (G) w)
    let T := (componentEquiv ((G).hom x y) (w.deg+r)).toLinearMap.comp
      (rawCoeffEval31 (homLiftWalkDown31 (G) w) e)
    change T ((c • f).val) = c • T f.val
    exact map_smul T c f.val

theorem originalResidueGraphUpLinear_coeff31 {r n : ℤ} {x y : Unit ⊕ S.supported.Obj}
    (f : multilinearTerms31 (G) r) (w : Table.Walk (liftTable (G)) x y) (h : w.deg+r=n) :
    rawCoeff31 (originalResidueGraphUpLinear31 S r f).val w h =
      componentEquiv ((G).hom x y) n
        (rawCoeff31 f.val (homLiftWalkDown31 (G) w)
          ((congrArg (fun i : ℤ => i+r) (homLiftWalkDown_deg31 (G) w)).trans h)) :=
  congrArg (fun t : TermsAt (liftTable (G)) r => t (x:=x) (y:=y) (n:=n) w h)
    (homLiftActualWalkCochain_coeff31 (G) f)

#print axioms originalResidueGraphUpLinear31
#print axioms originalResidueGraphUpLinear_coeff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
