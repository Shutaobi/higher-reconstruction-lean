import HigherReconstruction.OddRoofNormPair
import Mathlib.LinearAlgebra.Finsupp.LSum
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}


namespace Norm
open Submodule
variable {V A : Type} [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]


/-- Formal direct sum by the ordered pair of degrees. -/
abbrev Two (k V : Type) [Field k] [AddCommGroup V] [Module k V] :=
  (ℤ × ℤ) →₀ (V ⊗[k] V)

def pure (k : Type) [Field k] [Module k V] (p q : ℤ) (x y : V) : Two k V :=
  Finsupp.single (p,q) (x ⊗ₜ[k] y)

def twist (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    Two k V →ₗ[k] Two k V :=
  Finsupp.lsum k (fun t : ℤ × ℤ =>
    Weight.χ k ((t.1-1)*(t.2-1)) •
      (Finsupp.lsingle (t.2,t.1) : V ⊗[k] V →ₗ[k] Two k V).comp
        (TensorProduct.comm k V V).toLinearMap)

theorem flip_pure (k : Type) [Field k] [Module k V] (p q : ℤ) (x y : V) :
    twist k V (pure k p q x y) = Weight.χ k ((p-1)*(q-1)) • pure k q p y x := by
  rw [twist,pure,Finsupp.lsum_single,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,TensorProduct.comm_tmul]
  rfl

theorem linear_ext {f g : Two k V →ₗ[k] A}
    (h : ∀ p q x y, f (pure k p q x y) = g (pure k p q x y)) : f = g := by
  apply LinearMap.ext
  intro u
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y ex ey => rw [map_add,map_add,ex,ey]
  | single t a =>
    obtain ⟨p,q⟩ := t
    induction a using TensorProduct.induction_on with
    | zero => rw [Finsupp.single_zero,map_zero,map_zero]
    | add x y ex ey => rw [Finsupp.single_add,map_add,map_add,ex,ey]
    | tmul x y => exact h p q x y

theorem twist_twice (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    Function.Involutive (twist k V) := by
  have e : (twist k V).comp (twist k V) = LinearMap.id := by
    apply linear_ext
    intro p q x y
    rw [LinearMap.comp_apply,flip_pure,map_smul,flip_pure,smul_smul,
      mul_comm (q-1) (p-1),Weight.sign_square,one_smul,LinearMap.id_apply]
  exact fun x => LinearMap.congr_fun e x

variable [CharZero k]

def invariant (p q : ℤ) (x y : V) : fixedSpace (twist k V) :=
  transfer (twist k V) (twist_twice k V) ((relations (twist k V)).mkQ (pure k p q x y))

theorem polarized (p q : ℤ) (x y : V) : (invariant (k:=k) p q x y).val =
    pure k p q x y + Weight.χ k ((p-1)*(q-1)) • pure k q p y x := by
  rw [invariant,transfer_mk,flip_pure]

#print axioms flip_pure
#print axioms linear_ext
#print axioms twist_twice
#print axioms polarized
end Norm
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
