import HigherReconstruction.D5GeoCyclic

/-!
# The short arm traces and vanishing of the cubic parameter vector

The cyclic quotient is only a module. No multiplication of classes
in that quotient occurs in any of these calculations.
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

variable {T : Type*} [AddCommGroup T] [Module R T]
  (τ : S →ₗ[R] T) (cyc : ∀ x y, τ (x*y) = τ (y*x))

variable (h : R) (hh : h+h=1)

include cyc hh

theorem traceU : τ (D.U h) = -rp h b • (D.B τ 3 - D.B τ 4) := by
  rw [U,map_add,cyc,D.pos' h hh,map_smul,map_smul,D.B4]
  module

theorem traceW : τ (D.W h) = -rm h b • (D.B τ 3 + D.B τ 4) := by
  rw [W,map_add,cyc,D.neg' h hh,map_smul,map_smul,D.B5]
  module

theorem trace_w : τ D.w = -(b 3) • D.B τ 3 - b 4 • D.B τ 4 := by
  rw [← D.fork_sum h hh,map_add,D.traceU τ cyc h hh,D.traceW τ cyc h hh]
  have u : -rp h b • (D.B τ 3 - D.B τ 4) + -rm h b • (D.B τ 3 + D.B τ 4) =
      -(rp h b+rm h b) • D.B τ 3 - (rm h b-rp h b) • D.B τ 4 := by module
  rw [u,sum_r h hh,diff_r h hh]

theorem linear_zero : D.eval τ (Weyl.momentE b) = 0 := by
  have hw := D.backtrace τ cyc 1 (by decide)
  simp only [pow_one] at hw
  rw [D.eval_basis,← hw,D.trace_w τ cyc h hh]
  module

theorem trace_cross_right :
    τ (D.U h * D.W h * D.U h) = rp h b^2 • τ (D.W h) := by
  rw [cyc,← mul_assoc,← sq,D.U_sq h hh,smul_mul_assoc,D.left_W,map_smul]

theorem trace_cross_left :
    τ (D.W h * D.U h * D.W h) = rm h b^2 • τ (D.U h) := by
  rw [cyc,← mul_assoc,← sq,D.W_sq h hh,smul_mul_assoc,D.left_U,map_smul]

theorem trace_w3 :
    τ (D.w^3) =
      (rp h b^2 + 3*rm h b^2) • τ (D.U h) + (3*rp h b^2 + rm h b^2) • τ (D.W h) := by
  rw [← D.fork_sum h hh,pow_succ,sq]
  simp only [mul_add,add_mul,map_add]
  rw [D.trace_cross_right τ cyc h hh,D.trace_cross_left τ cyc h hh,
    mul_assoc (D.U h) (D.W h) (D.W h),mul_assoc (D.W h) (D.U h) (D.U h)]
  simp only [← sq,D.U_sq h hh,D.W_sq h hh,mul_smul_comm,smul_mul_assoc,
    D.left_U,D.left_W,D.right_U,D.right_W,map_smul]
  module

theorem trace_cube :
    τ (D.w^3) = -(b 3^3) • D.B τ 3 - b 4^3 • D.B τ 4 := by
  rw [D.trace_w3 τ cyc h hh,D.traceU τ cyc h hh,D.traceW τ cyc h hh]
  have u : (rp h b^2 + 3*rm h b^2) • (-rp h b • (D.B τ 3 - D.B τ 4)) +
      (3*rp h b^2 + rm h b^2) • (-rm h b • (D.B τ 3 + D.B τ 4)) =
      -((rp h b+rm h b)^3) • D.B τ 3 - (rm h b-rp h b)^3 • D.B τ 4 := by module
  rw [u,sum_r h hh,diff_r h hh]

theorem cubic_zero : D.eval τ (Weyl.momentE (fun i => b i^3)) = 0 := by
  have hw := D.backtrace τ cyc 3 (by decide)
  rw [D.eval_basis,← hw,D.trace_cube τ cyc h hh]
  module


end Diagram

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
