import HigherReconstruction.DiagonalBRTVSYStalkOmegaKernel

/-!
# Scalar compatibility on the actual first normalized syzygy

The transported action extends the given k-action on the existing
tensor carrier, without replacement or induction on the stage.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaKernel

open scoped TensorProduct
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable (W : Type u) [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]

theorem twisted_scalar (c : k) (x : ReducedTensor k R W) :
    twisted k R W (algebraMap k R c) x = c • x := by
  apply (equivalence k R W).injective
  apply Subtype.ext
  change back k R W (twisted k R W (algebraMap k R c) x) =
    back k R W (c • x)
  calc
    _ = (algebraMap k R c) • back k R W x := twisted_image k R W _ x
    _ = c • back k R W x :=
      IsScalarTower.algebraMap_smul (R:=k) (A:=R) c (back k R W x)
    _ = _ := ((back k R W).map_smul c x).symm

/-- The transported R-module is compatible with the same, existing
k-module on the normalized tensor carrier. -/
def transportedTower :
    letI : Module R (ReducedTensor k R W) := transportedModule k R W
    IsScalarTower k R (ReducedTensor k R W) := by
  letI : Module R (ReducedTensor k R W) := transportedModule k R W
  exact IsScalarTower.of_algebraMap_smul (R:=k) (A:=R) (twisted_scalar k R W)

def actionLinear :
    R →ₗ[k] ReducedTensor k R W →ₗ[k] ReducedTensor k R W := by
  letI : Module R (ReducedTensor k R W) := transportedModule k R W
  letI : IsScalarTower k R (ReducedTensor k R W) := transportedTower k R W
  refine LinearMap.mk₂ k (twisted k R W) ?_ ?_ ?_ ?_
  · intro r s x
    exact add_smul r s x
  · intro c r x
    exact smul_assoc c r x
  · intro r x y
    exact smul_add r x y
  · intro c r x
    change r • (c • x) = c • (r • x)
    calc
      r • (c • x) = r • ((algebraMap k R c) • x) :=
        congrArg (fun y : ReducedTensor k R W => r • y) (twisted_scalar k R W c x).symm
      _ = (r * algebraMap k R c) • x := (mul_smul r (algebraMap k R c) x).symm
      _ = (algebraMap k R c * r) • x :=
        congrArg (fun q : R => q • x) (mul_comm r (algebraMap k R c))
      _ = (algebraMap k R c) • (r • x) := mul_smul (algebraMap k R c) r x
      _ = c • (r • x) := twisted_scalar k R W c (r • x)

section Actual

local instance scalarStageR (M : Coh R) : Module R (stage k M 0) :=
  inferInstanceAs (Module R M.M)

local instance scalarStageTower (M : Coh R) : IsScalarTower k R (stage k M 0) where
  smul_assoc c r x := by
    change (c • r) • (show M.M from x) =
      (algebraMap k R c) • (r • (show M.M from x))
    rw [Algebra.smul_def, mul_smul]

/-- The degree-one differential will use this exact action on the same
stage-one carrier as the checked finite-stalk transition. -/
def actualActionLinear (M : Coh R) : R →ₗ[k] Row k M M 1 :=
  actionLinear k R (stage k M 0)

theorem actualActionLinear_scalar (M : Coh R) (c : k) (x : stage k M 1) :
    actualActionLinear k R M (algebraMap k R c) x = c • x :=
  twisted_scalar k R (stage k M 0) c x

theorem actualActionLinear_pure (M : Coh R) (r a : R) (x : stage k M 0) :
    actualActionLinear k R M r (letter k a ⊗ₜ[k] x) =
      letter k (r*a) ⊗ₜ[k] x - letter k r ⊗ₜ[k] (a • x) :=
  actual_twisted_tmul k R M r a x

end Actual

#print axioms twisted_scalar
#print axioms transportedTower
#print axioms actualActionLinear_scalar
#print axioms actualActionLinear_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaKernel
end
