import HigherReconstruction.PeifferSignedAngular
import HigherReconstruction.DiagonalKnorrerEndpoint

/-! # Hyperbolic extension of a genuine coordinate change -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
open MvPowerSeries
open FormalDiagonalHessian
open PointRecovery.Morita.Z2
universe u
variable {k I J : Type u} [Field k] [Fintype I] [Fintype J]
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

private theorem good (e : P k I ≃ₐ[k] P k J) :
    HasSubst (Sum.elim (fun i => incl (e (X i))) (pair (k:=k) (I:=J))) :=
  hasSubst_of_constantCoeff_zero (by
    intro i
    cases i with
    | inl i =>
      change constantCoeff (incl (e.toAlgHom (X i))) = 0
      exact (constant_map incl _).trans ((constant_map e.toAlgHom _).trans (constantCoeff_X _))
    | inr b => exact constantCoeff_X _)

def lifted (e : P k I ≃ₐ[k] P k J) : P k (Plus I) →ₐ[k] P k (Plus J) :=
  substAlgHom (good e)

theorem lifted_incl (e : P k I ≃ₐ[k] P k J) (f : P k I) :
    lifted e (incl f) = incl (e f) := by
  have h : (lifted e).comp incl = incl.comp e.toAlgHom := by
    apply disk_ext
    intro i
    change lifted e (incl (X i)) = incl (e (X i))
    rw [incl_X,lifted,old,substAlgHom_X]
    rfl
  exact DFunLike.congr_fun h f

theorem lifted_pair (e : P k I ≃ₐ[k] P k J) (b : Bool) :
    lifted e (pair b) = pair b := by
  rw [lifted,pair,substAlgHom_X]
  rfl

private theorem lifted_inv (e : P k I ≃ₐ[k] P k J) :
    Function.LeftInverse (lifted e.symm) (lifted e) := by
  have h : (lifted e.symm).comp (lifted e) = AlgHom.id k (P k (Plus I)) := by
    apply disk_ext
    intro i
    cases i with
    | inl i =>
      change lifted e.symm (lifted e (old i)) = old i
      rw [← incl_X,lifted_incl,lifted_incl,e.symm_apply_apply]
    | inr b =>
      change lifted e.symm (lifted e (pair b)) = pair b
      rw [lifted_pair,lifted_pair]
  exact DFunLike.congr_fun h

def rebase (e : P k I ≃ₐ[k] P k J) : P k (Plus I) ≃ₐ[k] P k (Plus J) :=
  AlgEquiv.ofBijective (lifted e) ⟨(lifted_inv e).injective,(lifted_inv e.symm).surjective⟩

theorem rebase_add (e : P k I ≃ₐ[k] P k J) (f : P k I) :
    rebase e (add f) = add (e f) := by
  change lifted e (add f) = _
  rw [add,add,map_add,map_mul,lifted_incl,lifted_pair,lifted_pair]

def rebaseIter (e : P k I ≃ₐ[k] P k J) : (n : ℕ) → P k (Extra I n) ≃ₐ[k] P k (Extra J n)
  | 0 => e
  | n+1 => rebase (rebaseIter e n)

theorem rebaseIter_potential (e : P k I ≃ₐ[k] P k J) (f : P k I) (n : ℕ) :
    rebaseIter e n (iterate f n) = iterate (e f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rebase (rebaseIter e n) (add (iterate f n)) = add (iterate (e f) n)
    rw [rebase_add,ih]

theorem rebaseIter_ring (e : P k I ≃ₐ[k] P k J) (f : P k I) (n : ℕ) :
    Nonempty (rings f n ≃ₐ[k] rings (e f) n) := by
  refine ⟨Ideal.quotientEquivAlg _ _ (rebaseIter e n) ?_⟩
  rw [Ideal.map_span,Set.image_singleton]
  exact congrArg (fun z : P k (Extra J n) => Ideal.span {z}) (rebaseIter_potential e f n).symm

#print axioms rebaseIter_potential
#print axioms rebaseIter_ring
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic

