import HigherReconstruction.OddRoofDR

/-! The **actual** graph endpoints, not universal quantified Taylor
extensions. The structure m contains the binary product; subtract it
before asking about normalization and positive weights. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable [CharZero k] (N : Graph.Network P)

abbrev operations (mode : Bool) : Arrays P := lift mode P.g P.g 1 N.m
def oddPoint : Arrays P := operations P N true - mu₁ P
def evenPoint : Arrays P := operations P N false - mu₀ P

theorem endpoint_fixed : Fixed (oddPoint P N) :=
  mem_fixed.mp ((fixedSpace k P.S).sub_mem
    (mem_fixed.mpr (network_fixed P N).1) (mem_fixed.mpr (mu_fixed P)))

theorem endpoint_restrict : restrict P (oddPoint P N) = evenPoint P N := by
  rw [oddPoint,evenPoint,map_sub,operations,operations,(network_fixed P N).2,determined P (mu_base P)]

theorem uncurved_graph (mode : Bool) : operations P N mode [] = 0 := by
  have h : N.m [] = 0 := Graph.vanish _ (w:=[]) (by simp)
  rw [operations,lift,List.map_nil,h,map_zero,smul_zero]

theorem graph_graded (mode : Bool) : ArrayGraded (wt mode P.g) 1 (operations P N mode) :=
  fun w x h => (N.grade.support mode w x h).1

theorem odd_low {w : List (E P)} (h : w.length < 3) : oddPoint P N w = 0 := by
  rw [oddPoint,Pi.sub_apply,sub_eq_zero]
  match w with
  | [] => exact uncurved_graph P N true
  | [x] => exact (P.to_odd N.minimal).zero x
  | [x,y] => exact (P.to_odd N.minimal).pair x y
  | _::_::_::_ => simp only [List.length_cons] at h; omega

theorem odd_normal : norm (P.u,0) (oddPoint P N) := by
  intro w hw
  by_cases e : w.length < 3
  · exact odd_low P N e
  have hl : 3 ≤ (w.map Prod.fst).length := by rw [List.length_map]; omega
  have h : P.u ∈ w.map Prod.fst := List.mem_map.mpr ⟨_,hw,rfl⟩
  have hb : mu₁ P w = 0 := by
    match w with
    | [] | [_] | [_,_] => simp at e
    | _::_::_::_ => rfl
  rw [oddPoint,Pi.sub_apply,hb,sub_zero,operations,lift,N.higher hl,
    Graph.unit _ h,map_zero,smul_zero]

theorem odd_member : oddPoint P N ∈ plusC P 1 := by
  have hc : operations P N true - mu₁ P ∈ oddC P 1 := by
    refine ⟨odd_normal P N,?_⟩
    classical
    intro w z hz
    rw [Pi.sub_apply,sub_eq_add_neg] at hz
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with h|h
    · exact graph_graded P N true w z h
    rw [Finsupp.support_neg,← dg₁_m] at h
    exact (d P).grade w z h
  exact ⟨hc,mem_fixed.mpr (endpoint_fixed P N)⟩

theorem odd_positive {M : ℤ} (large : 3*((Fintype.card I:ℤ)+1) < M) :
    oddPoint P N ∈ Pos P .fixed M 1 := by
  refine (tail_iff P).mpr ⟨odd_member P N,?_⟩
  intro w z hz
  have hk : 3 ≤ (w.length:ℤ) := by
    by_contra! e
    rw [odd_low P N (by omega)] at hz
    simp at hz
  change 1 ≤ weight P M true w z
  rw [weight,change_of_grade P (mode:=true) (odd_member P N).1.2 hz]
  have hp : 0 < (M-3*(Fintype.card I:ℤ)-1)*((w.length:ℤ)-2) :=
    mul_pos (by omega) (by omega)
  have hp' : 0 ≤ (Fintype.card I:ℤ)*((w.length:ℤ)-3) :=
    mul_nonneg (Nat.cast_nonneg _) (by omega)
  linarith [(exterior_interval P w z).1]

theorem even_positive {M : ℤ} (large : 3*((Fintype.card I:ℤ)+1) < M) :
    evenPoint P N ∈ Pos P .even M 1 := by
  rw [← endpoint_restrict]
  exact tail_literal P (odd_positive P N large)

#print axioms endpoint_fixed
#print axioms endpoint_restrict
#print axioms odd_low
#print axioms odd_normal
#print axioms odd_member
#print axioms odd_positive
#print axioms even_positive
end Prism
end Taylor
end HigherReconstruction.OddRoof
