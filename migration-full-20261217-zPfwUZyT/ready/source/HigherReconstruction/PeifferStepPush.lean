import HigherReconstruction.PeifferStep

/-! # A linear map on actual principal parts from a denominator comparison -/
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
variable (p : Step φ)

def op (z : Principal k R) : Principal k S :=
  p.translate (Classical.choose (slot_rep z)) (Classical.choose (Classical.choose_spec (slot_rep z)))

include b in
omit [IsScalarTower k (O k) R] in
theorem op_slot (i : ℕ) (x : R) : p.op (slot (k:=k) i x) = p.translate i x :=
  p.agree b _ _ _ _ (Classical.choose_spec (Classical.choose_spec (slot_rep _)))

def push : Principal k R →ₗ[k] Principal k S where
  toFun := p.op
  map_add' := by
    intro u v
    obtain ⟨i,x,rfl⟩ := slot_rep u
    obtain ⟨j,y,rfl⟩ := slot_rep v
    rw [slot_sum,p.op_slot b,p.op_slot b,p.op_slot b,map_add,p.shift,
      Nat.add_comm i j,p.shift]
  map_smul' := by
    intro c u
    obtain ⟨i,x,rfl⟩ := slot_rep u
    change p.op (c • slot (k:=k) i x) = c • p.op (slot (k:=k) i x)
    rw [← slot_smul,p.op_slot b,p.op_slot b,map_smul]

theorem push_slot (i : ℕ) (x : R) :
    p.push b (slot (k:=k) i x) = slot (k:=k) (p.n*i) (p.z^i * φ x) :=
  p.op_slot b i x

theorem push_left (a : R) (x : Principal k R) :
    p.push b (onPrincipal (k:=k) (LinearMap.mulLeft (O k) a) x) =
      onPrincipal (k:=k) (LinearMap.mulLeft (O k) (φ a)) (p.push b x) := by
  obtain ⟨i,y,rfl⟩ := slot_rep x
  rw [slot_apply,p.push_slot,p.push_slot,slot_apply]
  change slot (k:=k) (p.n*i) (p.z^i * φ (a*y)) =
    slot (k:=k) (p.n*i) (φ a * (p.z^i * φ y))
  have h : Commute p.z (φ a) := p.z_commutes b _
  rw [map_mul φ,← mul_assoc,(h.pow_left i).eq,mul_assoc]

theorem push_right (a : R) (x : Principal k R) :
    p.push b (onPrincipal (k:=k) (LinearMap.mulRight (O k) a) x) =
      onPrincipal (k:=k) (LinearMap.mulRight (O k) (φ a)) (p.push b x) := by
  obtain ⟨i,y,rfl⟩ := slot_rep x
  rw [slot_apply,p.push_slot,p.push_slot,slot_apply]
  change slot (k:=k) (p.n*i) (p.z^i * φ (y*a)) =
    slot (k:=k) (p.n*i) (p.z^i * φ y * φ a)
  rw [map_mul φ,mul_assoc]

#print axioms push
#print axioms push_left
#print axioms push_right
end Step
end Parameter
end HigherReconstruction.ResidueDual

