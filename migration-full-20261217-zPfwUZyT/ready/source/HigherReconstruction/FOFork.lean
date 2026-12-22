import HigherReconstruction.FOTravel

/-!
# The undeformed fork has two square-zero short loops and a cubic-zero sum
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish
open Edge
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} (D : Diagram b S)



/-- The five specialized moment relations, valid whenever the
    parameter coefficients act by zero in the target. -/
structure Centered : Prop where
  tip : D.X u₁ * D.X v₁ = 0
  chain : D.X u₂ * D.X v₂ = D.X v₁ * D.X u₁
  joint : D.X v₂ * D.X u₂ = D.X Edge.plus * D.X qplus + D.X Edge.minus * D.X qminus
  shortP : D.X qplus * D.X Edge.plus = 0
  shortM : D.X qminus * D.X Edge.minus = 0

theorem centered (h : ∀ i, algebraMap R S (b i) = 0) : Centered D where
  tip := by rw [D.first,Algebra.smul_def,map_sub,h,h,sub_zero,zero_mul]
  chain := sub_eq_zero.mp (by rw [D.second,Algebra.smul_def,map_sub,h,h,sub_zero,zero_mul])
  joint := (sub_eq_zero.mp (by rw [D.fork,Algebra.smul_def,map_sub,h,h,sub_zero,zero_mul])).symm
  shortP := by rw [D.pos,Algebra.smul_def,map_neg,map_sub,h,h,sub_zero,neg_zero,zero_mul]
  shortM := by rw [D.neg,Algebra.smul_def,map_neg,map_add,h,h,add_zero,neg_zero,zero_mul]

def P := D.X Edge.plus * D.X qplus
def M := D.X Edge.minus * D.X qminus

variable {D} (h : Centered D)
include h

theorem nilP : P D * P D = 0 := by
  rw [P,←mul_assoc,mul_assoc (D.X Edge.plus),h.shortP,mul_zero,zero_mul]

theorem nilM : M D * M D = 0 := by
  rw [M,←mul_assoc,mul_assoc (D.X Edge.minus),h.shortM,mul_zero,zero_mul]

theorem fork_cube : (P D + M D)*(P D + M D)*(P D + M D) = 0 := by
  have e : P D + M D = D.X v₂ * D.X u₂ := h.joint.symm
  have a : (D.X u₂*D.X v₂)*(D.X u₂*D.X v₂) = 0 := by
    rw [h.chain,←mul_assoc,mul_assoc (D.X v₁),h.tip,mul_zero,zero_mul]
  calc
    _ = D.X v₂ * ((D.X u₂ * D.X v₂)*(D.X u₂ * D.X v₂)) * D.X u₂ := by
      rw [e];simp only [mul_assoc]
    _ = 0 := by rw [a,mul_zero,zero_mul]

theorem alternating : P D*M D*P D + M D*P D*M D = 0 := by
  have e := fork_cube h
  have q : (P D + M D)*(P D + M D) = P D*M D + M D*P D := by
    rw [add_mul,mul_add,mul_add,nilP h,nilM h,zero_add,add_zero]
  rw [q,mul_add,add_mul,add_mul,mul_assoc (M D) (P D) (P D),nilP h,mul_zero,add_zero,
    mul_assoc (P D) (M D) (M D),nilM h,mul_zero,zero_add] at e
  exact e

#print axioms centered
#print axioms alternating
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Vanish

