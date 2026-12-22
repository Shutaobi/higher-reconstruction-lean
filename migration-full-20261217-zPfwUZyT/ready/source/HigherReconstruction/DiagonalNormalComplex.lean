import HigherReconstruction.DiagonalNormalComparison
import HigherReconstruction.DiagonalNormalLittle
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open Small
variable {M : Bimodule P X} {N : Bimodule P Y} {f : X →ₗ[k] Y}

theorem EMap.from_outer (deg : ∀ {p x}, x ∈ M.G p → f x ∈ N.G (d+p))
    (both : ∀ {p a}, a ∈ P.G p → ∀ b x,
      f (M.L a (M.R b x)) = parity k (d*p) • N.L a (N.R b (f x))) :
    EMap M N d f where
  deg := deg
  left := by
    intro p a ha x
    have e := both ha 1 x
    rwa [M.oneR,N.oneR] at e
  right := by
    intro b x
    have e := both P.unit b x
    simpa only [M.oneL,N.oneL,mul_zero,parity,zpow_zero,one_smul] using e

theorem delta_degree (P : Pieces k A) (n : ℕ) :
    EMap (large P (n+1)) (large P n) 1 (delta P.sign n) where
  deg := by intro p x hx;exact P.delta_grade hx (add_comm _ _)
  left := by intro p a ha x;rw [one_mul];exact P.signed_left ha x
  right b x := d_right P.sign b x

theorem epsilon_degree (P : Pieces k A) :
    EMap (large P 0) (regular P) 0 epsilon := by
  refine EMap.from_outer ?_ ?_
  · intro p x hx;rw [zero_add];exact P.epsilon_grade hx
  · intro p a ha b x
    change epsilon (left 0 a (right 0 b x)) = parity k (0*p) • (a * (epsilon x * b))
    rw [epsilon_outer,zero_mul,parity,zpow_zero,one_smul,mul_assoc]

def normalized (P : Pieces k A) : Complex P where
  X := Outer k A
  M := large P
  D := delta P.sign
  ε := epsilon
  linear := delta_degree P
  augment := epsilon_degree P
  onto := fun a => ⟨term 1 (empty A) a,by rw [epsilon_term,one_mul]⟩
  exact0 := lift_bottom P.sign
  exactS _ := lift_next P.sign
  proj := large_projective P

variable {I : Type} [Fintype I]

theorem mult_degree (P : Pieces k A) (I : Type) [Fintype I] :
    EMap (little P I 0) (regular P) 0 (mult 0) := by
  refine EMap.from_outer ?_ ?_
  · intro p x hx;rw [zero_add];exact mult_mem P hx
  · intro p a ha b x
    change mult 0 (actL 0 a (actR 0 b x)) = parity k (0*p) • (a * (mult 0 x * b))
    rw [zero_mul,parity,zpow_zero,one_smul]
    have e : (mult (k:=k) (A:=A) (I:=I) 0).comp ((actL 0 a).comp (actR 0 b)) =
        (LinearMap.mul k A a).comp (((LinearMap.mul k A).flip b).comp (mult 0)) := by
      refine space_ext fun m u v => ?_
      simp only [LinearMap.comp_apply,actR_single,actL_single,mult_apply]
      change (a*u)*(v*b) = a*(u*v*b)
      simp only [mul_assoc]
    exact LinearMap.congr_fun e x

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.FormalDiagonalHessian
variable [DecidableEq I] [CharZero k]

theorem derivative_degree (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (n : ℕ) :
    EMap (little (evenBar k I) I (n+1)) (little (evenBar k I) I n) 1 (derivative k I n) := by
  refine EMap.from_outer ?_ ?_
  · intro p x hx;exact derivative_mem hx (add_comm _ _)
  · intro p a ha b x;rw [one_mul];exact signed_actions ha b x

theorem shuffle_degree (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (n : ℕ) :
    EMap (little (evenBar k I) I n) (large (evenBar k I) n) 0 (shuffle k I n) := by
  refine EMap.from_outer ?_ ?_
  · intro p x hx;rw [zero_add];exact shuffle_mem hx
  · intro p a ha b x;rw [zero_mul,parity,zpow_zero,one_smul];exact shuffle_actions a b x

def dividedComplex (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :
    Complex (evenBar k I) where
  X := ModuleAt k I
  M := little (evenBar k I) I
  D := derivative k I
  ε := mult 0
  linear := derivative_degree k I
  augment := mult_degree (evenBar k I) I
  onto := mult_surjective
  exact0 := at_zero
  exactS _ := positive
  proj := little_projective (evenBar k I) I

def comparison (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :
    Complex.Arrow (dividedComplex k I) (normalized (evenBar k I)) where
  f := shuffle k I
  linear := shuffle_degree k I
  base := shuffle_augment
  step _ := shuffle_d

def resolution_equivalence (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :
    Complex.Inverse (comparison k I) := (comparison k I).inverse

#print axioms delta_degree
#print axioms normalized
#print axioms mult_degree
#print axioms derivative_degree
#print axioms shuffle_degree
#print axioms dividedComplex
#print axioms comparison
#print axioms resolution_equivalence
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
