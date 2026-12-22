import HigherReconstruction.GWClosed
import HigherReconstruction.GWIdentity

/-!
# The weighted Euler criterion in the same word-length coordinates as the Moser jet theorem
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Weights
open Chain
variable {w : J → ℕ}

variable [Fintype J]

theorem correct_mem {I : Submodule k (Series k J)}
    (hI : ClosedIdeal (order J) I) (h : Homogeneous w I)
    {P : Series k J} {i : J} (hp : dCyc (order J) i P ∈ I) : correct w P i ∈ I := by
  rw [correct_value]
  exact I.smul_mem _ (stable_scale _ hI h hp)

variable [CharZero k]

theorem weighted_membership (hw : ∀ a, 0 < w a) {I : Submodule k (Series k J)}
    (hI : ClosedIdeal (order J) I) (h : Homogeneous w I)
    {P : Series k J} (hp : Valid P) (hz : P 0 = 0)
    (hd : ∀ i, dCyc (order J) i P ∈ I) :
    PiNI (order J) I P := by
  have ho : ∀ a : J, 0 < order J a := fun _ => Nat.zero_lt_succ _
  apply InArrowImage.toPiNI ho
  refine ⟨correct w P,fun i => correct_mem hI h (hd i),?_⟩
  exact (cyclic_iff ho hp (sum_graded (correct_valid w hp))).mp (corrected_euler hw hp hz)

theorem weighted_delta (hw : ∀ a, 0 < w a) {x y : Free k J}
    (hx : Van 1 x) (hy : Van 1 y)
    (eq : jac (order J) (asFormal x).val = jac (order J) (asFormal y).val)
    (h : Homogeneous w (jac (order J) (asFormal x).val)) :
    PiNI (order J) (jac (order J) (asFormal x).val)
      ((asFormal y).val - (asFormal x).val) := by
  apply weighted_membership hw (jac_closed _ _) h
    ((asFormal y).property.sub (asFormal x).property)
  · rw [Pi.sub_apply,vanish_piece x hx 0 (by decide),vanish_piece y hy 0 (by decide),sub_zero]
  · intro i
    rw [dCyc_sub]
    apply Submodule.sub_mem
    · rw [eq]
      exact jac_contains (asFormal y).property i
    · exact jac_contains (asFormal x).property i

#print axioms weighted_delta
#print axioms weighted_membership
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
