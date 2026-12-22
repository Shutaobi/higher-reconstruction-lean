import HigherReconstruction.ContactBarDividedBoundary
import Mathlib.LinearAlgebra.PiTensorProduct
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Actual normalized middle bar tensors: quotient only the scalar unit,
take the finite tensor power, and place the divided shuffle in that space.
Neither tensor length nor internal degree is identified with cochain degree. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar

open scoped TensorProduct
open Finset
open HigherReconstruction.ContactFormal.BarAdjacent

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

def scalars (k A : Type) [Field k] [Ring A] [Algebra k A] : Submodule k A :=
  Submodule.span k ({1} : Set A)

abbrev Aug (k A : Type) [Field k] [Ring A] [Algebra k A] := A ⧸ scalars k A

def norm : A →ₗ[k] Aug k A := (scalars k A).mkQ

@[simp] theorem norm_one : norm (k:=k) (1 : A) = 0 := by
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (by simp))

@[simp] theorem norm_scalar (a : k) : norm (k:=k) (algebraMap k A a) = 0 := by
  have e : a • (1 : A) = algebraMap k A a := by simp [Algebra.smul_def]
  rw [← e, map_smul, norm_one, smul_zero]

abbrev Word (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ) :=
  ⨂[k] (_ : Fin n), Aug k A

def letterTensor {n : ℕ} (w : Fin n → A) : Word k A n :=
  PiTensorProduct.tprod k (fun i => norm (w i))

theorem unit_slot_zero {n : ℕ} (w : Fin n → A) (i : Fin n) (h : w i = 1) :
    letterTensor (k:=k) w = 0 := by
  apply (PiTensorProduct.tprod k).map_coord_zero i
  rw [h,norm_one]

theorem lin_ext {n : ℕ} {W : Type} [AddCommGroup W] [Module k W]
    {f g : Word k A n →ₗ[k] W}
    (h : ∀ w : Fin n → A, f (letterTensor w) = g (letterTensor w)) : f = g := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro w
  have e (i : Fin n) : ∃ a : A, norm (k:=k) a = w i := (scalars k A).mkQ_surjective (w i)
  choose a ha using e
  simpa only [LinearMap.compMultilinearMap_apply, letterTensor, ha] using h a

variable {C : Type} [Fintype C] [DecidableEq C]

def divided {n : ℕ} (color : Fin n → C) (v : C → A) : Word k A n :=
  (divisor (k:=k) (countColor color))⁻¹ •
    ∑ σ : Equiv.Perm (Fin n), letterTensor (v ∘ color ∘ σ)

theorem divided_eval {n : ℕ} {W : Type} [AddCommGroup W] [Module k W]
    (f : Word k A n →ₗ[k] W) (color : Fin n → C) (v : C → A) :
    f (divided color v) = (divisor (k:=k) (countColor color))⁻¹ •
      ∑ σ : Equiv.Perm (Fin n), f (letterTensor (v ∘ color ∘ σ)) := by
  simp only [divided,map_smul,map_sum]

#print axioms norm_scalar
#print axioms unit_slot_zero
#print axioms lin_ext
#print axioms divided_eval
end HigherReconstruction.ContactFormal.NormalizedBar
