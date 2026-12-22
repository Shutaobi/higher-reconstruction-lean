import HigherReconstruction.PeifferNodeOperators
import HigherReconstruction.PeifferNodeEnd

/-! # End_R(R ⊕ M) in skew coordinates, quotient and all
No NCCR or character formula is supplied: the only property beyond a
reflection needed for the skew presentation is the axes condition.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S]

namespace Reflection
variable (r : Reflection k S)

variable [NeZero (2:k)]
attribute [local instance] ownAlgebra
set_option maxHeartbeats 1000000

def both (p : S × S) : r.E := r.j p.1 + r.j p.2 * r.z

theorem both_apply (p : S × S) (x : r.V) :
    r.split (r.both p x) = p.1 * r.split x + p.2 * r.σ (r.split x) := by
  rw [both,LinearMap.add_apply,map_add,r.j_apply,Module.End.mul_apply,r.j_apply,r.z_apply]

variable {r} (P : r.Axes)
include P

theorem both_inj : Function.Injective r.both := by
  intro p q h
  have f (c : S) : p.1*c+p.2*r.σ c = q.1*c+q.2*r.σ c := by
    obtain ⟨v,rfl⟩ := r.split.surjective c
    rw [←r.both_apply,←r.both_apply,h]
  exact Prod.ext (skew_unique P _ _ _ _ f).1 (skew_unique P _ _ _ _ f).2

theorem both_surj : Function.Surjective r.both := by
  intro g
  let F : Module.End r.base S := r.split.toLinearMap.comp (g.comp r.split.symm.toLinearMap)
  obtain ⟨x,y,h⟩ := skew_exists P F
  refine ⟨(x,y),LinearMap.ext fun v => r.split.injective ?_⟩
  rw [r.both_apply]
  change x*r.split v+y*r.σ (r.split v) = r.split (g v)
  rw [←h]
  change r.split (g (r.split.symm (r.split v))) = _
  rw [r.split.symm_apply_apply]

def auslander : Auslander r.words r where
  j := r.j
  z := r.z
  sq := r.z_sq
  twist := r.z_twist
  average := r.average
  coords := ⟨both_inj P,both_surj P⟩

abbrev contraction (r : Reflection k S) := (FiniteQuotient.Standard.C r.base r.anti).A k

def actual : (FiniteQuotient.Standard.C r.base r.anti).A k ≃ₐ[k] O k :=
  (auslander P).series

end Reflection

attribute [local instance] Reflection.ownAlgebra

def node (k : Type u) [Field k] [NeZero (2:k)] :
    (reflection k).contraction ≃ₐ[k] O k :=
  Reflection.actual (axes k)

#print axioms Reflection.auslander
#print axioms node
end HigherReconstruction.ResidueDual.Node
