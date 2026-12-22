import HigherReconstruction.GKExtended

/-!
# Images of affine relations under the extending-vertex quotient
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u
variable {R : Type u} [CommRing R] {S : Type u} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}
  {B : Type u} [Ring B] [Algebra R B] {D : Diagram b B}



open BalancedModel
namespace Extending

variable {Λ : Type u} [Ring Λ] [Algebra R Λ] {q : Λ →ₐ[R] B}
    {H : Extended b Λ} (h : QuotientBy q (H.E none))

include h in
theorem removed : q H.U = 0 ∧ q H.Z = 0 := by
  constructor
  · rw [←H.sourceU,map_mul,h.kills,zero_mul]
  · rw [←H.targetZ,map_mul,h.kills,mul_zero]

/-- Quotient relations at each finite vertex. Both deleted arrows
vanish, so traversal at the second vertex has exactly two terms. -/
def erase : Diagram b B where
  E := fun i => q (H.E (some i))
  X := fun a => q (H.X a)
  ortho i j := by by_cases h : i = j <;> simpa [h] using congrArg q (H.ortho (some i) (some j))
  source a := by rw [←map_mul,H.source]
  target a := by rw [←map_mul,H.target]
  first := by rw [←map_mul,H.first,map_smul]
  second := by
    simpa only [map_sub,map_mul,map_smul,(removed h).1,mul_zero,sub_zero]
      using congrArg q H.second
  fork := by rw [←map_mul,←map_mul,←map_mul,←map_add,←map_sub,H.fork,map_smul]
  pos := by rw [←map_mul,H.pos,map_smul]
  neg := by rw [←map_mul,H.neg,map_smul]

theorem erased_one : Full (erase h) := by
  have a := congrArg q H.one
  simp only [map_add,h.kills,zero_add,map_one] at a
  exact a

#print axioms erased_one

end Extending

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

