import HigherReconstruction.DiagonalBRTVSYStalkRep
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The actual first suspended syzygy of a coherent stalk

The literal R-linear multiplication and normalized correction.
The kernel identification and twisted action are in later leaves.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaKernel

open scoped TensorProduct
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable (W : Type u) [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]

abbrev Ambient := R ⊗[k] W
abbrev ReducedTensor := Reduced k R ⊗[k] W

/-- Multiplication of the literal free R-module tensor with W. -/
def mu : Ambient k R W →ₗ[R] W :=
  TensorProduct.AlgebraTensorModule.lift (R:=k) (A:=R)
    ((LinearMap.restrictScalarsₗ (R:=k) (S:=R) (R₁:=R) (M:=W) (N:=W)).comp
      (LinearMap.lsmul R W))

theorem mu_tmul (r : R) (x : W) : mu k R W (r ⊗ₜ[k] x) = r • x := rfl

def reduction : Ambient k R W →ₗ[k] ReducedTensor k R W :=
  TensorProduct.map (LinearMap.range (Algebra.linearMap k R)).mkQ
    (LinearMap.id : W →ₗ[k] W)

omit [Module R W] [IsScalarTower k R W] in
theorem reduction_tmul (r : R) (x : W) :
    reduction k R W (r ⊗ₜ[k] x) = letter k r ⊗ₜ[k] x := rfl

def unitLift : W →ₗ[k] Ambient k R W := TensorProduct.mk k R W 1

def corrected : Ambient k R W →ₗ[k] Ambient k R W :=
  LinearMap.id - (unitLift k R W).comp ((mu k R W).restrictScalars k)

theorem corrected_tmul (r : R) (x : W) :
    corrected k R W (r ⊗ₜ[k] x) = r ⊗ₜ[k] x - 1 ⊗ₜ[k] (r • x) := rfl

theorem scalar_reduction_zero (c : k) (x : W) :
    corrected k R W (algebraMap k R c ⊗ₜ[k] x) = 0 := by
  have hr : (algebraMap k R c) = c • (1 : R) :=
    ((Algebra.smul_def c (1 : R)).trans (mul_one _)).symm
  have hx : (algebraMap k R c) • x = c • x := by
    rw [hr, smul_assoc, one_smul]
  rw [corrected_tmul, hx]
  exact sub_eq_zero.mpr ((congrArg (fun q : R => q ⊗ₜ[k] x) hr).trans
    (TensorProduct.smul_tmul (R:=k) c (1 : R) x))

#print axioms mu_tmul

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaKernel
end
