import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphUpLinear31
import HigherReconstruction.DiagonalWalkTableHomLiftActualDiffAt31

/-! The existing coefficient Hom-up on the original whole κ graph
commutes with the actual signed Walk differential. Both cochain
complexes already have universe u+1 from the original labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita TableHomLift31
open Table.Walk
open DiagonalTower (Chain)
universe u v t
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r : ℤ}
local notation "G" => originalResidueGraph31 S

private theorem originalResidueGraphUp_value_eq_of_coeff31
    {T : Type t} {L : Table.{u,v,t} k T} {x y : T} {r n : ℤ}
    {f g : RawTerms31 L r} (w : Table.Walk L x y) (h : w.deg+r=n)
    (e : rawCoeff31 f w h = rawCoeff31 g w h) : f x y w = g x y w := by
  subst n
  exact e

theorem originalResidueGraphUp_comm31 (f : multilinearTerms31 (G) r) :
    multilinearDiff31 (liftTable (G)) r (originalResidueGraphUpLinear31 S r f) =
      originalResidueGraphUpLinear31 S (r+1) (multilinearDiff31 (G) r f) := by
  apply Subtype.ext
  funext x y w
  have hw : w.deg+(r+1)=(w.deg+r)+1 := by omega
  have hu := homLiftActualWalkDiff_at31.{u,u,u+1} (G) f w
    (rfl : w.deg+r=w.deg+r)
  have hr := originalResidueGraphUpLinear_coeff31 S (multilinearDiff31 (G) r f) w hw
  exact originalResidueGraphUp_value_eq_of_coeff31 w hw (hu.trans hr.symm)

def originalResidueGraphUpChain31 :
    Chain (actualWalkHochschild31.{u,u,u+1} (G))
      (actualWalkHochschild31.{u,u+1,u+1} (liftTable (G))) where
  app := originalResidueGraphUpLinear31 S
  comm r f := originalResidueGraphUp_comm31 S f

#print axioms originalResidueGraphUp_comm31
#print axioms originalResidueGraphUpChain31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
