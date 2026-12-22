import HigherReconstruction.PeifferStepFunctor
/-! # Composition of the literal changes of cofinal denominator
TeX lines 4294–4302, d5:first-postnikov; no marked parameter. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter
universe u
variable {k R S T : Type u} [Field k] [Ring R] [Ring S] [Ring T]
    [Algebra (O k) R] [Algebra (O k) S] [Algebra (O k) T]
    [Algebra k R] [Algebra k S] [Algebra k T]
    [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] [IsScalarTower k (O k) T]
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 125000

namespace Step
variable {φ : R ≃ₐ[k] S} {ψ : S ≃ₐ[k] T}
    {ι κ : Type u} [Fintype ι] [Fintype κ]
    (b : Module.Basis ι (O k) R) (c : Module.Basis κ (O k) S)
    (p : Step φ) (q : Step ψ)

def unchanged (k R : Type u) [Field k] [Ring R] [Algebra k R] [Algebra (O k) R] :
    Step (AlgEquiv.refl : R ≃ₐ[k] R) :=
  ⟨1,1,by simp⟩

theorem compose_push (v : Principal k R) :
    (p.compose q).push b v = q.push c (p.push b v) := by
  obtain ⟨i,x,rfl⟩ := slot_rep v
  have h : Commute q.z (ψ p.z) := q.z_commutes c _
  have d : Commute (q.z ^ p.n) (ψ p.z) := h.pow_left _
  rw [push_slot,p.push_slot,q.push_slot]
  change slot (k:=k) (q.n*p.n*i) ((ψ p.z * q.z ^ p.n)^i * ψ (φ x)) = _
  rw [← d.eq,d.mul_pow,← pow_mul,Nat.mul_assoc,map_mul ψ,map_pow ψ,mul_assoc]

theorem unchanged_push (v : Principal k R) :
    (unchanged k R).push b v = v := by
  obtain ⟨i,x,rfl⟩ := slot_rep v
  rw [push_slot]
  simp [unchanged]

#print axioms compose_push
#print axioms unchanged_push
end Step

end HigherReconstruction.ResidueDual.Parameter

