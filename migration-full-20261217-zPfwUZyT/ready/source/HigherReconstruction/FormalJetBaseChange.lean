import HigherReconstruction.PeifferJetField
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-! Scalar extension at the literal finite polynomial jets. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
open scoped TensorProduct
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {J : Type w} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

def extendAlg (n : ℕ) : Layer k J n →ₐ[k] Layer K J n :=
  { __ := extend (algebraMap k K) J n
    commutes' a := by
      rw [← (cut (k:=k) (coordIdeal k J) n).commutes a,
        ← (cut (k:=k) (coordIdeal K J) n).commutes a,
        ← MvPowerSeries.c_eq_algebraMap,
        MvPowerSeries.algebraMap_apply]
      exact (extend_cut (algebraMap k K) (C a)).trans
        (congrArg (cut (k:=K) (coordIdeal K J) n) (MvPowerSeries.map_C _ _)) }

theorem extend_injective (n : ℕ) : Function.Injective (extend (algebraMap k K) J n) := by
  intro x y e
  apply (basis k J n).repr.injective
  ext i
  apply (algebraMap k K).injective
  rw [← extend_repr, ← extend_repr, e]

def theta (n : ℕ) : (K ⊗[k] Layer k J n) →ₐ[K] Layer K J n :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) (extendAlg (J:=J) n) fun _ _ => Commute.all _ _

theorem theta_tmul (n : ℕ) (a : K) (b : Layer k J n) :
    theta (k:=k) (K:=K) (J:=J) n (a ⊗ₜ[k] b) = a • extend (algebraMap k K) J n b := by
  rw [theta,Algebra.TensorProduct.lift_tmul,Algebra.smul_def]
  rfl

def jetIso (n : ℕ) : (K ⊗[k] Layer k J n) ≃ₐ[K] Layer K J n := by
  let b := (basis k J n).baseChange K
  let e : (K ⊗[k] Layer k J n) ≃ₗ[K] Layer K J n := b.repr.trans (basis K J n).repr.symm
  have he : (theta (k:=k) (K:=K) (J:=J) n).toLinearMap = e.toLinearMap := by
    apply b.ext
    intro i
    change theta (k:=k) (K:=K) (J:=J) n (b i) = e (b i)
    have leftEq : theta (k:=k) (K:=K) (J:=J) n (b i) = basis K J n i := by
      rw [show b i = (1 : K) ⊗ₜ[k] (basis k J n i) from Module.Basis.baseChange_apply _ _ _,
        theta_tmul,one_smul,extend_basis]
    rw [leftEq]
    change _ = (basis K J n).repr.symm (b.repr (b i))
    rw [Module.Basis.repr_self,Module.Basis.repr_symm_single]
    simp
  refine AlgEquiv.ofBijective (theta (k:=k) (K:=K) (J:=J) n) ?_
  change Function.Bijective ((theta (k:=k) (K:=K) (J:=J) n).toLinearMap)
  rw [he]
  exact e.bijective

theorem jetIso_cut (f : MvPowerSeries J k) (n : ℕ) :
    jetIso (k:=k) (K:=K) (J:=J) n ((1 : K) ⊗ₜ[k] cut (k:=k) (coordIdeal k J) n f) =
      cut (k:=K) (coordIdeal K J) n (MvPowerSeries.map (algebraMap k K) f) := by
  change theta (k:=k) (K:=K) (J:=J) n ((1 : K) ⊗ₜ[k] cut (k:=k) (coordIdeal k J) n f) = _
  rw [theta_tmul,one_smul,extend_cut]

omit [Fintype J] [DecidableEq J] in
theorem coeff_map_injective :
    Function.Injective (MvPowerSeries.map (σ:=J) (algebraMap k K)) := by
  intro f g h
  ext d
  apply (algebraMap k K).injective
  rw [← MvPowerSeries.coeff_map,← MvPowerSeries.coeff_map,h]

#print axioms jetIso_cut
#print axioms coeff_map_injective
end HigherReconstruction.ContactDescent.Disk
