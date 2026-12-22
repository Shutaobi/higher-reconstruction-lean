import HigherReconstruction.PeifferNodeTrace
import HigherReconstruction.PeifferNodeNoFree

/-! # Reflexivity and the genuine opposite algebra of the completed node -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open Module
universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (r : Reflection k S)

def ReflexiveChart : Prop :=
  IsReflexive r.base r.V ∧ IsReflexive r.base r.anti ∧
    IsReflexive r.base (Dual r.base r.V) ∧
    ∃ θ : r.Eᵐᵒᵖ ≃ₐ[r.base] End r.base (Dual r.base r.V),
      ∀ a f x, θ (MulOpposite.op a) f x = f (a x)

variable {r} [NeZero (2:k)]
theorem reflexive_of_axes (P : r.Axes) : ReflexiveChart r := by
  haveI := Reflection.generator_reflexive P
  exact ⟨inferInstance,Reflection.odd_reflexive P,inferInstance,
    Reflection.endOpp P,Reflection.endOpp_apply P⟩

theorem node_reflexive (k : Type u) [Field k] [NeZero (2:k)] :
    ReflexiveChart (reflection k) := reflexive_of_axes (axes k)

#print axioms node_reflexive
end HigherReconstruction.ResidueDual.Node
