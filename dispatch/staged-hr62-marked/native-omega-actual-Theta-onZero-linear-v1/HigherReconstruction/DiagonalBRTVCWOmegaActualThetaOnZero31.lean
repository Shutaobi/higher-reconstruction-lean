import HigherReconstruction.DiagonalBRTVCWBoundedSingularHom
import HigherReconstruction.DiagonalBRTVBoundedQuotientWord

/-! The actual zero-length generator maps into the actual full SY
direct limit by the original ordinary arity-zero Θ. Its linearity
uses precisely the restriction-of-scalars on the existing block. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedCoh (Homogeneous)
open BoundedQuotient (block)
open BoundedSingularHom (Limit j)
open BoundedTheta (thetaHomogeneous thetaHomogeneous_positive)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

def actualSYThetaOnZero31 (K : BoundedCoh R → Prop) (A B : BoundedCoh R) (q : ℤ) :
    (block k K A 0 B q : Type (u+1)) →ₗ[k] Limit k A B q where
  toFun x := j k A B q 0
    (thetaHomogeneous k q (show ULift.{u+1,u} (Homogeneous A B q) from x).down)
  map_add' x y := by
    change j k A B q 0 (thetaHomogeneous k q
      ((show ULift.{u+1,u} (Homogeneous A B q) from x).down +
        (show ULift.{u+1,u} (Homogeneous A B q) from y).down)) =
      j k A B q 0 (thetaHomogeneous k q (show ULift.{u+1,u} (Homogeneous A B q) from x).down) +
      j k A B q 0 (thetaHomogeneous k q (show ULift.{u+1,u} (Homogeneous A B q) from y).down)
    rw [← map_add]
    apply congrArg (j k A B q 0)
    funext p i
    cases p with
    | zero =>
      apply LinearMap.ext
      intro z
      rfl
    | succ p =>
      simp only [thetaHomogeneous_positive,Pi.add_apply,zero_add]
  map_smul' c x := by
    change j k A B q 0 (thetaHomogeneous k q
      ((algebraMap k R c) • (show ULift.{u+1,u} (Homogeneous A B q) from x).down)) =
      c • j k A B q 0 (thetaHomogeneous k q (show ULift.{u+1,u} (Homogeneous A B q) from x).down)
    rw [← map_smul]
    apply congrArg (j k A B q 0)
    funext p i
    cases p with
    | zero =>
      apply LinearMap.ext
      intro z
      rfl
    | succ p =>
      simp only [thetaHomogeneous_positive,Pi.smul_apply,smul_zero]

theorem actualSYThetaOnZero_apply31 (K : BoundedCoh R → Prop) (A B : BoundedCoh R)
    (q : ℤ) (f : Homogeneous A B q) :
    actualSYThetaOnZero31 k K A B q (ULift.up f) = j k A B q 0 (thetaHomogeneous k q f) := rfl

#print axioms actualSYThetaOnZero31
#print axioms actualSYThetaOnZero_apply31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
