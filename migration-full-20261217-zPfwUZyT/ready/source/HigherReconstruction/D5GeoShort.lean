import HigherReconstruction.D5GeoDiagram
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The two short leaves and the fork

All identities hold in the noncommutative algebra; only the scalar
polynomial identities are discharged by commutative normalization.
Here h denotes the scalar 1/2.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

open Edge
namespace Diagram
variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
  {b : Weyl.Vec R} (D : Diagram b S)

def rp (h : R) (b : Weyl.Vec R) := h*(b 3-b 4)
def rm (h : R) (b : Weyl.Vec R) := h*(b 3+b 4)
def δ (b : Weyl.Vec R) := b 3*b 4

variable (h : R)
def U := D.X Edge.plus * D.X qplus + rp h b • D.E 2
def W := D.X Edge.minus * D.X qminus + rm h b • D.E 2

theorem left_U : D.E 2 * D.U h = D.U h := by
  erw [U,mul_add,← mul_assoc,D.source Edge.plus,mul_smul_comm,D.idem]

theorem right_U : D.U h * D.E 2 = D.U h := by
  erw [U,add_mul,mul_assoc,D.target qplus,smul_mul_assoc,D.idem]

theorem left_W : D.E 2 * D.W h = D.W h := by
  erw [W,mul_add,← mul_assoc,D.source Edge.minus,mul_smul_comm,D.idem]

theorem right_W : D.W h * D.E 2 = D.W h := by
  erw [W,add_mul,mul_assoc,D.target qminus,smul_mul_assoc,D.idem]

theorem shift_square (p q e f : S) (r : R) (he : e*e=e)
    (hp : e*p=p) (hq : q*e=q) (hf : f*q=q) (ht : q*p=-(r+r) • f) :
    (p*q + r • e)^2 = r^2 • e := by
  have h₁ : p*q*(p*q) = -(r+r) • (p*q) := by
    rw [mul_assoc,← mul_assoc q,ht,smul_mul_assoc,hf,mul_smul_comm]
  rw [sq,add_mul,mul_add,mul_add,h₁,mul_smul_comm,mul_assoc,hq,smul_mul_assoc,
    ← mul_assoc e,hp,smul_mul_assoc,mul_smul_comm,he,smul_smul,sq,neg_smul,add_smul]
  abel

variable (hh : h+h=1)

include hh

theorem half (x : R) : h*x + h*x = x := by rw [← add_mul,hh,one_mul]

theorem sum_r (b : Weyl.Vec R) : rp h b + rm h b = b 3 := by
  unfold rp rm
  rw [← mul_add,show b 3-b 4+(b 3+b 4)=b 3+b 3 by abel,mul_add,half h hh]

theorem diff_r (b : Weyl.Vec R) : rm h b - rp h b = b 4 := by
  unfold rp rm
  rw [← mul_sub,show b 3+b 4-(b 3-b 4)=b 4+b 4 by abel,mul_add,half h hh]

theorem diff_square (b : Weyl.Vec R) : rm h b^2 - rp h b^2 = δ b := by
  rw [sq_sub_sq,sum_r' h hh b,diff_r h hh];rfl
where
  sum_r' (h : R) (hh : h+h=1) (b : Weyl.Vec R) : rm h b + rp h b = b 3 :=
    (add_comm _ _).trans (sum_r h hh b)

theorem pos' : D.X qplus * D.X Edge.plus = -(rp h b+rp h b) • D.E 3 := by
  rw [D.pos,rp,half h hh]

theorem neg' : D.X qminus * D.X Edge.minus = -(rm h b+rm h b) • D.E 4 := by
  rw [D.neg,rm,half h hh]

theorem U_sq : D.U h ^ 2 = rp h b ^ 2 • D.E 2 :=
  shift_square _ _ _ _ _ (D.idem 2) (D.source Edge.plus) (D.target qplus)
    (D.source qplus) (D.pos' h hh)

theorem W_sq : D.W h ^ 2 = rm h b ^ 2 • D.E 2 :=
  shift_square _ _ _ _ _ (D.idem 2) (D.source Edge.minus) (D.target qminus)
    (D.source qminus) (D.neg' h hh)

theorem fork_sum : D.U h + D.W h = D.w := by
  rw [U,W,add_add_add_comm,← add_smul,sum_r h hh,eq_add_of_sub_eq D.fork,w,sub_smul]
  abel

theorem anti : D.U h * D.w + D.w * D.U h = D.w ^ 2 - δ b • D.E 2 := by
  have h₂ : D.W h * D.W h - D.U h * D.U h = δ b • D.E 2 := by
    rw [← sq,← sq,D.W_sq h hh,D.U_sq h hh,← sub_smul,diff_square h hh]
  rw [← h₂,← D.fork_sum h hh,sq]
  simp only [mul_add,add_mul]
  abel


end Diagram

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
