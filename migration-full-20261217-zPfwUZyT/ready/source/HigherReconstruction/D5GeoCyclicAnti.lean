import HigherReconstruction.D5GeoForkTrace

/-! # Cyclic identities for Uw, Uw² and the long detour -/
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

theorem twice_U : (2:R) • τ (D.U h) = -(b 3-b 4) • (D.B τ 3 - D.B τ 4) := by
  rw [D.traceU τ cyc h hh,smul_smul,mul_neg,two_mul,rp,half h hh]

theorem twice_Uw :
    (2:R) • τ (D.U h * D.w) = τ (D.w^2) - δ b • τ (D.E 2) := by
  have e := congrArg τ (D.anti h hh)
  rw [map_add,cyc D.w,map_sub,map_smul] at e
  rw [two_smul]; exact e

theorem twice_Uw2 :
    (2:R) • τ (D.U h * D.w^2) = τ (D.w^3) - δ b • τ D.w := by
  have e := congrArg (fun x => τ (x * D.w)) (D.anti h hh)
  change τ ((D.U h*D.w+D.w*D.U h)*D.w) = τ ((D.w^2-δ b • D.E 2)*D.w) at e
  rw [add_mul,sub_mul,smul_mul_assoc,D.left_w,← pow_succ,map_add,map_sub,map_smul,
    mul_assoc (D.w),cyc D.w (D.U h * D.w),mul_assoc,← sq] at e
  rw [two_smul]; exact e

omit cyc hh in
theorem expand_qp (opp : b 1 = -b 0) :
    D.q * D.p = D.w^2 + (b 0-b 2) • D.w - (b 0*b 2) • D.E 2 := by
  rw [D.qp opp,add_mul,mul_sub,mul_sub,mul_smul_comm,D.right_w,smul_mul_assoc,D.left_w,
    smul_mul_assoc,mul_smul_comm,D.idem,smul_smul,sub_smul,sq]
  abel

omit hh in
theorem detour_trace (opp : b 1 = -b 0) :
    τ (D.p * D.U h * D.q) =
    τ (D.U h * D.w^2) + (b 0-b 2) • τ (D.U h * D.w) - (b 0*b 2) • τ (D.U h) := by
  rw [mul_assoc,cyc D.p, mul_assoc,D.expand_qp opp,mul_sub,mul_add,mul_smul_comm,
    mul_smul_comm,D.right_U,map_sub,map_add,map_smul,map_smul]

theorem twice_z (opp : b 1 = -b 0) :
    (2:R) • τ (D.z h) =
    (τ (D.w^3) - δ b • τ D.w) +
      (b 0-b 2) • (τ (D.w^2) - δ b • τ (D.E 2)) -
      (b 0*b 2) • (-(b 3-b 4) • (D.B τ 3-D.B τ 4)) -
      (2*γ b) • τ (D.E 0) := by
  rw [z,map_sub,map_smul,D.detour_trace τ cyc h opp,
    smul_sub,smul_sub,smul_add,smul_comm (2:R) (b 0-b 2),smul_comm (2:R) (b 0*b 2),
    D.twice_Uw2 τ cyc h hh,D.twice_Uw τ cyc h hh,D.twice_U τ cyc h hh,smul_smul (2:R) (γ b)]


end Diagram

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
