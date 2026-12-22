import HigherReconstruction.PeifferBridge
import HigherReconstruction.FRPresent

/-!
# Descent of maps killing the extending vertex through the ordinary quotient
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


variable {Λ : Type u} [Ring Λ] [Algebra R Λ] {q : Λ →ₐ[R] B} {e : Λ}

/-- Universal property derived from the actual finite sandwich kernel. -/
theorem factor (h : QuotientBy q e) (f : Λ →ₐ[R] S) (hf : f e = 0) :
    ∃ g : B →ₐ[R] S, ∀ x, g (q x) = f x := by
  choose inv hi using h.onto
  have fac (x : Λ) : f (inv (q x)) = f x := by
    have ker : q (inv (q x) - x) = 0 := by rw [map_sub,hi,sub_self]
    have test : f (inv (q x) - x) = 0 := h.sums (fun t => f t = 0) (map_zero f)
      (fun a b => by dsimp only; rw [map_mul,map_mul,hf,mul_zero,zero_mul])
      (fun a b ha hb => by dsimp only at *; rw [map_add,ha,hb,zero_add]) _ ker
    rwa [map_sub,sub_eq_zero] at test
  let g : B →ₐ[R] S := {
    toFun := fun b => f (inv b)
    map_zero' := by rw [←map_zero q,fac,map_zero]
    map_one' := by rw [←map_one q,fac,map_one]
    map_add' := by
      intro x y
      obtain ⟨a,rfl⟩ := h.onto x
      obtain ⟨b,rfl⟩ := h.onto y
      rw [←map_add,fac,fac,fac,map_add]
    map_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := h.onto x
      obtain ⟨b,rfl⟩ := h.onto y
      rw [←map_mul,fac,fac,fac,map_mul]
    commutes' := fun r => by rw [←q.commutes r,fac,f.commutes] }
  exact ⟨g,fac⟩

#print axioms factor

end Extending

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

