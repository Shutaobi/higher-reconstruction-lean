import HigherReconstruction.DiagonalBRTVActualOriginalResidueLeftLiftLinear31
import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftActualCochain31
import HigherReconstruction.DiagonalWalkTableHomLiftActualDiffAt31

/-! The exact actual differential square for the left κ singleton.
The same-universe Chain uses only the existing literal coefficient
lift on its source; there is no claim about mixed words or a bridge
from an arbitrary model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31
open Table.Walk
open DiagonalTower (Chain)
universe u v t
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r : ℤ}
local notation "B" => originalResidueLeftUpTable31 S
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S

private theorem originalResidueValue_eq_of_coeff31 {T : Type t} {L : Table.{u,v,t} k T}
    {x y : T} {r n : ℤ} {f g : RawTerms31 L r}
    (w : Table.Walk L x y) (h : w.deg+r=n)
    (e : rawCoeff31 f w h = rawCoeff31 g w h) : f x y w = g x y w := by
  subst n
  exact e

theorem originalResidueLeftUp_comm31 (f : multilinearTerms31 (B) r) :
    multilinearDiff31 (liftTable (B)) r (originalResidueLeftUpLinear31 S r f) =
      originalResidueLeftUpLinear31 S (r+1) (multilinearDiff31 (B) r f) := by
  apply Subtype.ext
  funext x y w
  let g := multilinearDiff31 (B) r f
  have hw : w.deg+(r+1)=(w.deg+r)+1 := by omega
  have hd : (homLiftWalkDown31 (B) w).deg+(r+1)=(w.deg+r)+1 := by
    rw [homLiftWalkDown_deg31]
    exact hw
  have hu := homLiftActualWalkDiff_at31.{u,u,0} (B) f w (rfl : w.deg+r=w.deg+r)
  have hr := congrArg (fun t : TermsAt (liftTable (B)) (r+1) => t w hw)
    (homLiftActualWalkCochain_coeff31 (B) g)
  change rawCoeff31 ((homLiftActualWalkCochain31 (B) g).val) w hw =
    componentEquiv ((B).hom x y) ((w.deg+r)+1) (rawCoeff31 g.val (homLiftWalkDown31 (B) w) hd) at hr
  exact originalResidueValue_eq_of_coeff31 w hw (hu.trans hr.symm)

def originalResidueLeftUpChain31 :
    Chain (liftCochain (actualWalkHochschild31.{u,u,0} (B)))
      (actualWalkHochschild31.{u,u+1,0} (liftTable (B))) where
  app r := (originalResidueLeftUpLinear31 S r).comp
    (componentEquiv (actualWalkHochschild31.{u,u,0} (B)) r).symm.toLinearMap
  comm r f := originalResidueLeftUp_comm31 S ((componentEquiv (actualWalkHochschild31.{u,u,0} (B)) r).symm f)

theorem originalResidueGraphLeftActualCochainUp_d31 (f : multilinearTerms31 (G) r) :
    multilinearDiff31 (liftTable (B)) r
      (actualWalkPull31.{u,u+1,0,u+1} (originalResidueGraphLeftHomLiftTotal31 S) r
        (homLiftActualWalkCochain31 (G) f)) =
    originalResidueLeftUpLinear31 S (r+1)
      (actualWalkPull31.{u,u,0,u+1} (Hoch.left_total (F)) (r+1) (multilinearDiff31 (G) r f)) := by
  have h := originalResidueGraphLeftActualCochainUp31 S f
  change actualWalkPull31.{u,u+1,0,u+1} (originalResidueGraphLeftHomLiftTotal31 S) r
    (homLiftActualWalkCochain31 (G) f) =
      originalResidueLeftUpLinear31 S r (actualWalkPull31.{u,u,0,u+1} (Hoch.left_total (F)) r f) at h
  rw [h,originalResidueLeftUp_comm31 S,actualWalkPull31_comm.{u,u,0,u+1}]

#print axioms originalResidueLeftUp_comm31
#print axioms originalResidueLeftUpChain31
#print axioms originalResidueGraphLeftActualCochainUp_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
