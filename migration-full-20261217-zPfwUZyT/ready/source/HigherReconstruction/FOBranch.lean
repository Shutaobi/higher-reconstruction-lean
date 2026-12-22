import HigherReconstruction.FOEnd
import HigherReconstruction.FOFork

/-!
# Four excursions from the trivalent vertex must vanish
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish
open Edge
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} (D : Diagram b S)



variable {D} (h : Centered D)
include h

theorem fork {x : S} {n : ℕ} (hx : x * D.E 2 = x)
    (p : Halt D (n+1) (x * P D)) (m : Halt D (n+1) (x * M D)) :
    Halt D (n+3) x := by
  have b : Halt D (n+1) (x*D.X v₂*D.X u₂) := by
    rw [mul_assoc,h.joint,mul_add]
    exact add p m
  apply at2 hx
  · apply at1 (at_end D v₂ x)
    · apply at0 (at_end D v₁ _)
      rw [mul_assoc,←h.chain,←mul_assoc]
      exact follow b v₂
    · exact b
  · apply at3 (at_end D Edge.plus x)
    rw [mul_assoc];exact p
  · apply at4 (at_end D Edge.minus x)
    rw [mul_assoc];exact m

theorem mate : P D * M D * P D * M D = 0 := by
  rw [eq_neg_of_add_eq_zero_left (alternating h),neg_mul,mul_assoc _ (M D),nilM h,
    mul_zero,neg_zero]

theorem mate' : M D * P D * M D * P D = 0 := by
  rw [eq_neg_of_add_eq_zero_right (alternating h),neg_mul,mul_assoc _ (P D),nilP h,
    mul_zero,neg_zero]

#print axioms fork
#print axioms mate
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish

