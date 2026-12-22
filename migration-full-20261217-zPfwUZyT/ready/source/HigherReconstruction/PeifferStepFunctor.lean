import HigherReconstruction.PeifferStepIso

/-! # Independence and functoriality of change of parameters -/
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

def identity (k R : Type u) [Field k] [Ring R] [Algebra k R] [Algebra (O k) R] :
    Step (AlgEquiv.refl : R ≃ₐ[k] R) where
  n := 1
  z := 1
  eq := by rw [pow_one,mul_one]; rfl

theorem identity_apply (x : Principal k R) : (identity k R).push b x = x := by
  obtain ⟨i,x,rfl⟩ := slot_rep x
  rw [push_slot]
  change slot (k:=k) (1*i) ((1:R)^i*x) = _
  rw [one_mul,one_pow,one_mul]

variable {U : Type u} [Ring U] [Algebra k U] [Algebra (O k) U] [IsScalarTower k (O k) U]
  {ψ : S ≃ₐ[k] U} (p : Step φ) (q : Step ψ)
  {κ : Type u} [Fintype κ] (c : Module.Basis κ (O k) S)

def compose : Step (φ.trans ψ) where
  n := q.n*p.n
  z := ψ p.z * q.z^p.n
  eq := by
    rw [← q.clear,← map_pow,p.eq,map_mul,mul_assoc]
    rfl

theorem comp_apply (x : Principal k R) :
    (p.compose q).push b x = q.push c (p.push b x) := by
  obtain ⟨i,x,rfl⟩ := slot_rep x
  rw [push_slot,p.push_slot,q.push_slot,map_mul ψ,map_pow ψ]
  change slot (k:=k) (q.n*p.n*i) ((ψ p.z * q.z^p.n)^i * ψ (φ x)) =
    slot (k:=k) (q.n*(p.n*i)) (q.z^(p.n*i) * (ψ p.z^i * ψ (φ x)))
  have h : Commute q.z (ψ p.z) := q.z_commutes c _
  rw [Nat.mul_assoc,(h.pow_left p.n).symm.mul_pow,← pow_mul,
    ((h.pow_left (p.n*i)).pow_right i).symm.eq,mul_assoc]

variable [IsLocalRing (O k)] {τ : Type u} [Fintype τ] (d : Module.Basis τ (O k) U)

theorem canonical_id (x : Principal k R) :
    (chosen b (AlgEquiv.refl : R ≃ₐ[k] R)).push b x = x :=
  ((chosen b (AlgEquiv.refl : R ≃ₐ[k] R)).independent b b (identity k R)
    (identity k R) x).trans (identity_apply b x)

include d in
theorem canonical_comp (φ : R ≃ₐ[k] S) (ψ : S ≃ₐ[k] U) (x : Principal k R) :
    (chosen b (φ.trans ψ)).push b x = (chosen c ψ).push c ((chosen b φ).push b x) :=
  ((chosen b (φ.trans ψ)).independent b d (chosen d (φ.trans ψ).symm)
    ((chosen b φ).compose (chosen c ψ)) x).trans
      ((chosen b φ).comp_apply b (chosen c ψ) c x)

#print axioms canonical_id
#print axioms canonical_comp
#print axioms identity_apply
#print axioms comp_apply
end Step
end Parameter
end HigherReconstruction.ResidueDual

