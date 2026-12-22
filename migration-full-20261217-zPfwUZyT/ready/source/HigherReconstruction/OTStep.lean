import HigherReconstruction.PeifferStepIso

/-!
# Cofinal parameters: composing two exponent changes on actual principal parts
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter
open scoped Classical
universe u
variable {k R S T : Type u} [Field k] [Ring R] [Ring S] [Ring T]
  [Algebra (O k) R] [Algebra (O k) S] [Algebra (O k) T]
  [Algebra k R] [Algebra k S] [Algebra k T]
  [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] [IsScalarTower k (O k) T]

namespace Step
variable {φ : R ≃ₐ[k] S} {ψ : S ≃ₐ[k] T}
  {ι κ : Type u} [Fintype ι] [Fintype κ]
  (b : Module.Basis ι (O k) R) (c : Module.Basis κ (O k) S)
  (p : Step φ) (q : Step ψ)

def chain : Step (φ.trans ψ) where
  n := q.n * p.n
  z := q.z ^ p.n * ψ p.z
  eq := by
    have hc : Commute (ψ (p.z)) (q.z^p.n) := (show Commute _ _ from
      (show Commute q.z (ψ p.z) from q.z_commutes c _).symm.pow_right p.n)
    rw [← q.clear p.n,←map_pow,p.eq,map_mul,AlgEquiv.trans_apply,mul_assoc,hc.eq]

theorem push_chain (v : Principal k R) :
    q.push c (p.push b v) = (chain c p q).push b v := by
  obtain ⟨i,x,rfl⟩ := slot_rep v
  rw [push_slot,push_slot,push_slot]
  have hc : Commute (q.z^p.n) (ψ p.z) := (show Commute q.z (ψ p.z) from
    q.z_commutes c _).pow_left p.n
  change slot (k:=k) (q.n*(p.n*i)) (q.z^(p.n*i) * ψ (p.z^i * φ x)) =
    slot (k:=k) ((q.n*p.n)*i) ((q.z ^ p.n * ψ p.z)^i * ψ (φ x))
  rw [Nat.mul_assoc,hc.mul_pow,map_mul ψ,map_pow ψ,pow_mul,mul_assoc]

#print axioms chain
#print axioms push_chain
end Step
end HigherReconstruction.ResidueDual.Parameter
