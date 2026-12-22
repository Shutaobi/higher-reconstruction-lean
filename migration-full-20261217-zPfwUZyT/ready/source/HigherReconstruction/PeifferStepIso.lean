import HigherReconstruction.PeifferStepPush
import HigherReconstruction.PeifferOmegaTransport

/-! # The constructed change-of-parameter map on H¹ is invertible

The inverse identity holds for *any* two choices of exponents. The input
is a bare k-algebra isomorphism; no parameter compatibility or choice of
local-cohomology map is required.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual
open scoped TensorProduct
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra (O k) R]


open PowerSeries
namespace Parameter

variable {S : Type u} [Ring S] [Algebra (O k) S] 
  [Algebra k R] [IsScalarTower k (O k) R] [Algebra k S] [IsScalarTower k (O k) S]
  {ι : Type u} [Fintype ι] (b : Module.Basis ι (O k) R)


variable {φ : R ≃ₐ[k] S}

namespace Step
variable (p : Step φ) {κ : Type u} [Fintype κ] (c : Module.Basis κ (O k) S)
  (q : Step φ.symm)

omit [Algebra k R] [IsScalarTower k (O k) R] in
theorem slot_cross (n m : ℕ) (x y : R)
    (h : parameter k R ^ m * x = parameter k R ^ n * y) :
    slot (k:=k) n x = slot (k:=k) m y := by
  rw [← slot_scale n m x,← slot_scale m n y,Nat.add_comm m n,h]

omit [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] in
theorem rev_clear (i : ℕ) :
    parameter k R ^ i * (q.z ^ (p.n*i) * φ.symm (p.z ^ i)) =
      parameter k R ^ (q.n * (p.n * i)) := by
  have a : parameter k R ^ i * φ.symm (p.z ^ i) = φ.symm (parameter k S ^ (p.n*i)) := by
    apply φ.injective
    rw [map_mul φ,map_pow φ,φ.apply_symm_apply,φ.apply_symm_apply,p.clear]
  have h : parameter k R ^ i * q.z ^ (p.n*i) = q.z ^ (p.n*i) * parameter k R ^ i := by
    rw [parameter,← map_pow,Algebra.commutes]
  rw [← mul_assoc,h,mul_assoc,a,map_pow φ.symm,← central,q.clear]

theorem inverse (v : Principal k R) : q.push c (p.push b v) = v := by
  obtain ⟨i,x,rfl⟩ := slot_rep v
  rw [p.push_slot,q.push_slot,map_mul φ.symm,φ.symm_apply_apply]
  apply slot_cross
  rw [← mul_assoc (q.z^(p.n*i)),← mul_assoc,p.rev_clear q i]

include c q in
theorem independent (t : Step φ) (v : Principal k R) :
    p.push b v = t.push b v := by
  have inj : Function.Injective (q.push c) :=
    Function.LeftInverse.injective (f:=q.push c) (g:=p.push b) (q.inverse c b p)
  apply inj
  rw [p.inverse b c q,t.inverse b c q]

def equiv : Principal k R ≃ₗ[k] Principal k S where
  toLinearMap := p.push b
  invFun := q.push c
  left_inv := p.inverse b c q
  right_inv := q.inverse c b p

#print axioms equiv
#print axioms independent
end Step

variable {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  (F : Parameter k A R) (G : Parameter k B S) (a : A ≃ₐ[k] B) [IsLocalRing (O k)]

def intrinsic : LocalMap F G a where
  loc := (Step.chosen F.basis (F.bar G a)).equiv F.basis G.basis
    (Step.chosen G.basis (F.bar G a).symm)
  left := (Step.chosen F.basis (F.bar G a)).push_left F.basis
  right := (Step.chosen F.basis (F.bar G a)).push_right F.basis

#print axioms intrinsic
end Parameter
end HigherReconstruction.ResidueDual

