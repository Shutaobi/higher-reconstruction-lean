import HigherReconstruction.PeifferKoszulSkew

/-! # Signs of the two reflected parameters
Both middle degrees use the same involution (−τ,−τ,+τ). We order
the second exterior basis as (13,23,12), a cyclic permutation;
the last column becomes (−Y,X,Z) and the top action returns to τ. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient MulOpposite
universe u
variable {k S Λ F : Type u} [Field k] [CommRing S] [Algebra k S]
  [Ring Λ] [Algebra k Λ] {r : Reflection k S} {W : IdempotentWords k Λ}
  [AddCommGroup F] [Module k F] [Module S F]

open RegularOps

namespace Semi
variable (t : Semi r F)

def wedge : Semi r (Three F) where
  τ := (-t.τ).prodMap ((-t.τ).prodMap t.τ)
  sq := by
    rintro ⟨x,y,z⟩
    change (-t.τ (-t.τ x),-t.τ (-t.τ y),t.τ (t.τ z)) = (x,y,z)
    simp only [map_neg,neg_neg,t.sq x,t.sq y,t.sq z]
  twist := by
    rintro a ⟨x,y,z⟩
    change (-t.τ (a • x),-t.τ (a • y),t.τ (a • z)) =
      (r.σ a • (-t.τ x),r.σ a • (-t.τ y),r.σ a • t.τ z)
    simp only [t.twist,smul_neg]

structure Oriented (d : RegularOps S F) : Prop where
  odd_x : ∀ x, t.τ (d.x x) = -d.x (t.τ x)
  odd_y : ∀ x, t.τ (d.y x) = -d.y (t.τ x)
  even_z : ∀ x, t.τ (d.z x) = d.z (t.τ x)

def cycle : Three F →ₗ[S] Three F where
  toFun p := (p.2.2,p.1,p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rotate : Three F →ₗ[S] Three F where
  toFun p := (p.2.1,p.2.2,p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Oriented
variable {t} {d : RegularOps S F} (o : t.Oriented d)

include o in
theorem first (p : Three F) : d.first (t.wedge.τ p) = t.τ (d.first p) := by
  rcases p with ⟨x,y,z⟩
  change d.x (-t.τ x) + d.y (-t.τ y) + d.z (t.τ z) = t.τ (d.x x + d.y y + d.z z)
  rw [map_add,map_add,o.odd_x,o.odd_y,o.even_z,map_neg,map_neg]

include o in
theorem second (p : Three F) :
    d.second (cycle (S:=S) (t.wedge.τ p)) = t.wedge.τ (d.second (cycle (S:=S) p)) := by
  rcases p with ⟨x,y,z⟩
  change (-(d.y (t.τ z)+d.z (-t.τ x)),d.x (t.τ z)-d.z (-t.τ y),
    d.x (-t.τ x)+d.y (-t.τ y)) =
    (-t.τ (-(d.y z+d.z x)), -t.τ (d.x z-d.z y), t.τ (d.x x+d.y y))
  simp only [map_neg,map_add,map_sub,o.odd_x,o.odd_y,o.even_z]
  exact Prod.ext (by dsimp;abel) (Prod.ext (by dsimp;abel) rfl)

include o in
theorem third (x : F) :
    rotate (S:=S) (d.third (t.τ x)) = t.wedge.τ (rotate (S:=S) (d.third x)) := by
  change (-d.y (t.τ x),d.x (t.τ x),d.z (t.τ x)) =
    (-t.τ (-d.y x),-t.τ (d.x x),t.τ (d.z x))
  simp only [map_neg,o.odd_y,o.odd_x,o.even_z,neg_neg]

#print axioms first
#print axioms second
#print axioms third
end Oriented
end Semi
end HigherReconstruction.ResidueDual.Node
