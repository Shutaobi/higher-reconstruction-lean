import HigherReconstruction.D5GeoDiagram
import Mathlib.Tactic.Abel

/-!
# Backtracking along the two long edges

Indices b(0), b(1), b(2) correspond to x₁,x₂,x₃ in the text.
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

theorem w₁_alt : D.w₁ = D.X u₁ * D.X v₁ + b 1 • D.E 0 := by
  erw [w₁,D.first,sub_smul,sub_add_cancel]

theorem w₂_alt : D.w₂ = D.X u₂ * D.X v₂ + b 2 • D.E 1 := by
  erw [w₂,eq_add_of_sub_eq D.second,sub_smul];abel

theorem cross_u₁ : D.w₁ * D.X u₁ = D.X u₁ * D.w₂ := by
  erw [D.w₁_alt,w₂,add_mul,smul_mul_assoc,D.source u₁,mul_assoc,mul_add,mul_smul_comm,D.target u₁]

theorem cross_v₁ : D.X v₁ * D.w₁ = D.w₂ * D.X v₁ := by
  erw [D.w₁_alt,w₂,mul_add,mul_smul_comm,D.target v₁,add_mul,smul_mul_assoc,D.source v₁,mul_assoc]

theorem cross_u₂ : D.w₂ * D.X u₂ = D.X u₂ * D.w := by
  erw [D.w₂_alt,w,add_mul,smul_mul_assoc,D.source u₂,mul_assoc,mul_add,mul_smul_comm,D.target u₂]

theorem cross_v₂ : D.X v₂ * D.w₂ = D.w * D.X v₂ := by
  erw [D.w₂_alt,w,mul_add,mul_smul_comm,D.target v₂,add_mul,smul_mul_assoc,D.source v₂,mul_assoc]

theorem pw : D.p * D.w = b 0 • D.p := by
  erw [p,mul_assoc,← D.cross_u₂,← mul_assoc,← D.cross_u₁,w₁,smul_mul_assoc,D.source u₁,
    smul_mul_assoc]

theorem wq : D.w * D.q = b 0 • D.q := by
  erw [q,← mul_assoc,← D.cross_v₂,mul_assoc,← D.cross_v₁,w₁,mul_smul_comm,D.target v₁,
    mul_smul_comm]

theorem pv₂ : D.p * D.X v₂ = (b 0-b 2) • D.X u₁ := by
  erw [p,mul_assoc,eq_sub_of_add_eq D.w₂_alt.symm,mul_sub,mul_smul_comm,D.target u₁,
    ← D.cross_u₁,w₁,smul_mul_assoc,D.source u₁,sub_smul]

theorem u₂q : D.X u₂ * D.q = (b 0-b 2) • D.X v₁ := by
  erw [q,← mul_assoc,eq_sub_of_add_eq D.w₂_alt.symm,sub_mul,smul_mul_assoc,D.source v₁,
    ← D.cross_v₁,w₁,mul_smul_comm,D.target v₁,sub_smul]

theorem pq : D.p * D.q = ((b 0-b 2)*(b 0-b 1)) • D.E 0 := by
  erw [q,← mul_assoc,D.pv₂,smul_mul_assoc,D.first,mul_smul]

theorem qfirst (h : b 1 = -b 0) : D.q * D.X u₁ = D.w * D.X v₂ + b 0 • D.X v₂ := by
  erw [q,mul_assoc,← D.cross_v₂,w₂,mul_add,mul_smul_comm,D.target v₂,h,neg_smul];abel

theorem firstp (h : b 1 = -b 0) : D.X v₁ * D.p = D.X u₂ * D.w + b 0 • D.X u₂ := by
  erw [p,← mul_assoc,← D.cross_u₂,w₂,add_mul,smul_mul_assoc,D.source u₂,h,neg_smul];abel

theorem qp (h : b 1 = -b 0) :
    D.q * D.p = (D.w + b 0 • D.E 2) * (D.w - b 2 • D.E 2) := by
  erw [p,← mul_assoc,D.qfirst h,show D.w - b 2 • D.E 2 = D.X v₂ * D.X u₂ by
    erw [w,add_sub_cancel_right],← mul_assoc,add_mul D.w,smul_mul_assoc,D.source v₂]


end Diagram

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
