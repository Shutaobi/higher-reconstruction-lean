import HigherReconstruction.D5GeoShort
import HigherReconstruction.D5GeoBacktrack

/-!
# The detour pUq* and the subtracted scalar multiple

The reverse identity is calculated directly, without postulating an
involution on a quotient of completed paths.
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

def γ (b : Weyl.Vec R) := (b 0^2-δ b)*(b 0-b 2)

variable (h : R)

def z := D.p * D.U h * D.q - γ b • D.E 0

theorem left_z : D.E 0 * D.z h = D.z h := by
  rw [z,mul_sub,← mul_assoc,← mul_assoc,D.left_p,mul_smul_comm,D.idem]

theorem right_z : D.z h * D.E 0 = D.z h := by
  rw [z,sub_mul,mul_assoc,D.right_q,smul_mul_assoc,D.idem]

variable (hh : h+h=1) (opp : b 1 = -b 0)
include hh

theorem anti_left :
    D.p * (D.U h * D.w + D.w * D.U h) = (b 0^2-δ b) • D.p := by
  rw [D.anti h hh,mul_sub,mul_smul_comm,D.right_p,sq,← mul_assoc,D.pw,smul_mul_assoc,
    D.pw,smul_smul,sub_smul,sq]

theorem anti_right :
    (D.U h * D.w + D.w * D.U h) * D.q = (b 0^2-δ b) • D.q := by
  rw [D.anti h hh,sub_mul,smul_mul_assoc,D.left_q,sq,mul_assoc,D.wq,mul_smul_comm,
    D.wq,smul_smul,sub_smul,sq]

include opp

theorem detour_right :
    D.p * D.U h * D.q * D.X u₁ = γ b • D.X u₁ := by
  calc
    _ = D.p * (D.U h * D.w + D.w * D.U h) * D.X v₂ := by
      rw [mul_assoc _ D.q,D.qfirst opp,mul_add,mul_smul_comm,
        mul_add D.p,← mul_assoc D.p D.w,D.pw,smul_mul_assoc,add_mul,smul_mul_assoc]
      simp only [mul_assoc]
    _ = _ := by rw [D.anti_left h hh,smul_mul_assoc,D.pv₂,smul_smul,γ]

theorem detour_left :
    D.X v₁ * (D.p * D.U h * D.q) = γ b • D.X v₁ := by
  calc
    _ = D.X u₂ * ((D.U h * D.w + D.w * D.U h) * D.q) := by
      rw [← mul_assoc,← mul_assoc,D.firstp opp,add_mul,smul_mul_assoc,add_mul,smul_mul_assoc,
        add_mul (D.U h * D.w),mul_assoc (D.U h),D.wq,mul_smul_comm,mul_add (D.X u₂),
        mul_smul_comm,add_comm]
      simp only [mul_assoc]
    _ = _ := by rw [D.anti_right h hh,mul_smul_comm,D.u₂q,smul_smul,γ]

theorem zu : D.z h * D.X u₁ = 0 := by
  erw [z,sub_mul,D.detour_right h hh opp,smul_mul_assoc,D.source u₁,sub_self]

theorem vz : D.X v₁ * D.z h = 0 := by
  erw [z,mul_sub,D.detour_left h hh opp,mul_smul_comm,D.target v₁,sub_self]

theorem αz : b 0 • D.z h = 0 := by
  have hzero : (b 0 + b 0) • D.z h = 0 := by
    have e := congrArg (fun x => x * D.X v₁) (D.zu h hh opp)
    change D.z h * D.X u₁ * D.X v₁ = (0:S) * D.X v₁ at e
    rw [mul_assoc,D.first,mul_smul_comm,D.right_z,opp,sub_neg_eq_add,zero_mul] at e
    exact e
  have e := congrArg (fun x : S => h • x) hzero
  change h • ((b 0 + b 0) • D.z h) = h • (0:S) at e
  rw [smul_smul,mul_add,half h hh,smul_zero] at e
  exact e

theorem square (hg : b 0 ∣ γ b) : D.z h ^ 2 = 0 := by
  obtain ⟨d,hd⟩ := hg
  have hp : D.z h * D.p = 0 := by rw [p,← mul_assoc,D.zu h hh opp,zero_mul]
  rw [sq]
  conv_lhs => rhs;rw [z]
  rw [mul_sub,← mul_assoc,← mul_assoc,hp,zero_mul,zero_mul,mul_smul_comm,D.right_z,
    hd,mul_comm (b 0),mul_smul,D.αz h hh opp,smul_zero,sub_zero]


end Diagram

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
