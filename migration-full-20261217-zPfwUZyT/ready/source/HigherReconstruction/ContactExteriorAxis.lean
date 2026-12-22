import HigherReconstruction.AbsoluteLaurentExact

/-! The signed tensor contraction for one exterior diagonal direction on
the actual divided-power basis. Coefficients have finite support in
resolution degree, without any finiteness requirement on their module. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.ExteriorAxis

open Finsupp HigherReconstruction.AbsoluteFixture
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

def coeff (f : V →ₗ[k] V) : Jets V →ₗ[k] Jets V :=
  Finsupp.mapRange.linearMap f

@[simp] theorem coeff_at (f : V →ₗ[k] V) (x : Jets V) (n : ℕ) :
    coeff f x n = f (x n) := rfl

@[simp] theorem coeff_single (f : V →ₗ[k] V) (n : ℕ) (a : V) :
    coeff f (single n a) = single n (f a) := by
  ext m
  by_cases h : n = m
  · subst m
    simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

theorem coeff_lower (f : V →ₗ[k] V) (x : Jets V) :
    coeff f (lower k x) = lower k (coeff f x) := by
  ext i
  rfl

theorem coeff_raise (f : V →ₗ[k] V) (x : Jets V) :
    coeff f (raise k x) = raise k (coeff f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single n a => simp

abbrev Axis (V : Type*) [Zero V] := Jets V × Jets V

def differential (d : V →ₗ[k] V) : Axis V →ₗ[k] Axis V where
  toFun z := (coeff d z.1, lower k z.1 - coeff d z.2)
  map_add' x y := by simp [sub_add_sub_comm]
  map_smul' c x := by simp [smul_sub]

def homotopy : Axis V →ₗ[k] Axis V :=
  (raise k ∘ₗ LinearMap.snd k (Jets V) (Jets V)).prod 0

def project : Axis V →ₗ[k] V :=
  Finsupp.lapply 0 ∘ₗ LinearMap.fst k (Jets V) (Jets V)

def include0 : V →ₗ[k] Axis V := (Finsupp.lsingle 0).prod 0

@[simp] theorem d_apply (d : V →ₗ[k] V) (z : Axis V) :
    differential d z = (coeff d z.1, lower k z.1 - coeff d z.2) := rfl

@[simp] theorem h_apply (z : Axis V) :
    homotopy (k:=k) z = (raise k z.2, 0) := rfl

@[simp] theorem p_apply (z : Axis V) : project (k:=k) z = z.1 0 := rfl
@[simp] theorem i_apply (v : V) : include0 (k:=k) v = (single 0 v, 0) := rfl

@[simp] theorem p_i (v : V) : project (k:=k) (include0 (k:=k) v) = v := by simp

theorem d_square (d : V →ₗ[k] V) (h : ∀ x, d (d x) = 0) (z : Axis V) :
    differential d (differential d z) = 0 := by
  have h' (x : Jets V) : coeff d (coeff d x) = 0 := by
    ext
    simp [h]
  simp [h', coeff_lower]

theorem p_chain (d : V →ₗ[k] V) (z : Axis V) :
    project (k:=k) (differential d z) = d (project (k:=k) z) := by simp

theorem i_chain (d : V →ₗ[k] V) (v : V) :
    differential d (include0 (k:=k) v) = include0 (k:=k) (d v) := by simp

theorem deformation_retract (d : V →ₗ[k] V) (z : Axis V) :
    differential d (homotopy (k:=k) z) + homotopy (k:=k) (differential d z)
      + include0 (k:=k) (project (k:=k) z) = z := by
  rcases z with ⟨x,y⟩
  simp only [d_apply,h_apply,p_apply,i_apply,Prod.mk_add_mk,map_zero,sub_zero,
    coeff_raise,lower_raise,map_sub,add_zero]
  rw [add_sub_cancel, raise_lower]

@[simp] theorem h_squared (z : Axis V) :
    homotopy (k:=k) (homotopy (k:=k) z) = 0 := by simp

@[simp] theorem p_h (z : Axis V) : project (k:=k) (homotopy (k:=k) z) = 0 := by
  rcases z with ⟨_,y⟩
  simp only [h_apply,p_apply]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single n a => simp

@[simp] theorem h_i (v : V) : homotopy (k:=k) (include0 (k:=k) v) = 0 := by simp

#print axioms d_square
#print axioms deformation_retract
end HigherReconstruction.ContactFormal.ExteriorAxis
