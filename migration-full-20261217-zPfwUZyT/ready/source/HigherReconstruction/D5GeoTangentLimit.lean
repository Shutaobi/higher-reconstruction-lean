import HigherReconstruction.D5GeoQuadratic

/-! # Closed endpoint equations and continuity estimates for the moment -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

variable {a : Weyl.Vec (Base K)}

theorem mul_difference {z y v w : Space a} {n : ℕ}
    (h : z-v ∈ depth a n) (g : y-w ∈ depth a n) :
    z*y-v*w ∈ depth a n := by
  have e := (depth a n).add_mem (in_cut_right h y) (in_cut_left v g)
  simpa only [mul_sub,sub_mul,sub_add_sub_cancel] using e

theorem bracket_difference {z y v w : Space a} {n : ℕ}
    (h : z-v ∈ depth a n) (g : y-w ∈ depth a n) :
    bracket z y - bracket v w ∈ depth a n := by
  rw [bracket,bracket,sub_sub_sub_comm]
  exact (depth a n).sub_mem (mul_difference h g) (mul_difference g h)

theorem moment_difference {U W : Edge → Space a} {n : ℕ} (h : Deep a n (U-W)) :
    moment U - moment W ∈ depth a n := by
  have g (j : Edge) :
      bracket (U j) (U (rev j)) - bracket (W j) (W (rev j)) ∈ depth a n :=
    bracket_difference (h j) (h (rev j))
  simp only [moment,oriented,add_sub_add_comm]
  exact (depth a n).add_mem ((depth a n).add_mem ((depth a n).add_mem
    (g Edge.u₁) (g Edge.u₂)) (g Edge.plus)) (g Edge.minus)

theorem tangent_limit {U : Edge → Space a} {W : ℕ → Edge → Space a}
    (h : ∀ n, Tangent a (W n)) (near : ∀ n, Deep a n (U-W n)) : Tangent a U := by
  refine ⟨?_,fun j => ?_⟩
  · intro j
    constructor
    · apply sub_eq_zero.mp
      apply closed_zero
      intro n
      have e := (depth a n).sub_mem (in_cut_left (vertex a (src j)) (near n j)) (near n j)
      simpa only [Pi.sub_apply,mul_sub,((h n).1 j).1,sub_sub_sub_cancel_right] using e
    · apply sub_eq_zero.mp
      apply closed_zero
      intro n
      have e := (depth a n).sub_mem (in_cut_right (near n j) (vertex a (src (rev j)))) (near n j)
      simpa only [Pi.sub_apply,sub_mul,((h n).1 j).2,sub_sub_sub_cancel_right] using e
  · simpa only [Pi.sub_apply,sub_add_sub_cancel] using
      (depth a 2).add_mem (near 2 j) ((h 2).2 j)


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
