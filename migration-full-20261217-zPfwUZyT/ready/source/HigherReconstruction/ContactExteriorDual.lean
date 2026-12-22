import HigherReconstruction.ContactExteriorTensor

/-! Ordinary powers versus divided powers and the unrestricted
linear dual of the actual finite-support resolution cells. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.ExteriorAxis

open Finsupp HigherReconstruction.AbsoluteFixture
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

def weight (c : ℕ → k) : Jets V →ₗ[k] Jets V :=
  Finsupp.lsum k fun n => c n • Finsupp.lsingle n

@[simp] theorem weight_single (c : ℕ → k) (n : ℕ) (x : V) :
    weight c (single n x) = single n (c n • x) := by
  simp [weight,Finsupp.smul_single]

def deriv : Jets V →ₗ[k] Jets V :=
  lower k ∘ₗ weight (fun n => (n:k))

theorem scale_derivative (x : Jets V) :
    lower k (weight (fun n => (n.factorial:k)) x) =
      weight (fun n => (n.factorial:k)) (deriv (k:=k) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single n x =>
    cases n with
    | zero => simp [deriv]
    | succ n =>
      simp only [weight_single,lower_single_succ,deriv,LinearMap.comp_apply]
      rw [smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm (n.factorial:k)]

def dividedScale [CharZero k] : Jets V ≃ₗ[k] Jets V where
  toLinearMap := weight (fun n => (n.factorial:k))
  invFun := weight (fun n => (n.factorial:k)⁻¹)
  left_inv x := by
    show weight (fun n => (n.factorial:k)⁻¹) (weight (fun n => (n.factorial:k)) x) = x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | single n x =>
      have h : (n.factorial:k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp [smul_smul, h]
  right_inv x := by
    show weight (fun n => (n.factorial:k)) (weight (fun n => (n.factorial:k)⁻¹) x) = x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | single n x =>
      have h : (n.factorial:k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp [smul_smul, h]

variable {ι W : Type u} [AddCommGroup W] [Module k W]

def unpack (f : (ι →₀ V) →ₗ[k] W) : ι → V →ₗ[k] W :=
  fun n => f ∘ₗ Finsupp.lsingle n

def pack (f : ι → V →ₗ[k] W) : (ι →₀ V) →ₗ[k] W := Finsupp.lsum k f

@[simp] theorem unpack_pack (f : ι → V →ₗ[k] W) : unpack (pack f) = f := by
  ext n x
  simp [unpack,pack]

@[simp] theorem pack_unpack (f : (ι →₀ V) →ₗ[k] W) : pack (unpack f) = f := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single n a => simp [pack,unpack]

def unrestrictedDual : ((ι →₀ V) →ₗ[k] W) ≃ (ι → V →ₗ[k] W) where
  toFun := unpack
  invFun := pack
  left_inv := pack_unpack
  right_inv := unpack_pack

#print axioms scale_derivative
#print axioms dividedScale
#print axioms unrestrictedDual
end HigherReconstruction.ContactFormal.ExteriorAxis
