import HigherReconstruction.MoserJacobianClosure
import HigherReconstruction.MoserTangentSpan
import HigherReconstruction.MoserJetCyclicQuotient

/-!
The cyclic derivative loses exactly one word length: its n-jet depends
on the (n+1)-jet of the potential. This compares the actual completed
cyclic derivative with the same polynomial derivative on the actual
finite representative, not an unindexed or continuous cochain model.
-/

noncomputable section
namespace HigherReconstruction.Moser.InverseLimit

open Finset

variable {k X : Type*} [Field k] [DecidableEq X]

def completedDeriv (i : X) (W : WordSeries k X) : WordSeries k X :=
  ⟨dCyc (fun _ : X => 1) i W.val,dCyc_graded i W.property⟩

theorem polyJet_deriv_flat (i : X) (W : WordSeries k X) (n : ℕ) :
    polyJet n (deriv k i (flatten (trunc (n+1) W))) = trunc n (completedDeriv i W) := by
  apply Subtype.ext
  funext d
  apply Finsupp.ext
  intro u
  change evalPoly (letter k) (deriv k i (flatten (trunc (n+1) W))) d.val u =
    deriv k i (W.val (d.val+1)) u
  rw [evalPoly_letters, select_length_coeff]
  by_cases h : u.length = d.val
  · rw [if_pos h, flatten, map_sum]
    change Finsupp.lapply (R := k) u (∑ a : Fin (n+1), deriv k i ((trunc (n+1) W).val a)) = _
    rw [map_sum]
    let j : Fin (n+1) := ⟨d.val+1, Nat.succ_lt_succ d.isLt⟩
    rw [Finset.sum_eq_single j]
    · rfl
    · intro a _ ha
      by_cases hz : a.val < 1
      · rw [(deriv_weight (fun _ : X => 1) i ((trunc (n+1) W).property a)).2 hz]
        rfl
      · apply homogeneous_support (deriv_weight (fun _ : X => 1) i
          ((trunc (n+1) W).property a)).1
        rw [unitWeight, h]
        intro he
        apply ha
        apply Fin.ext
        change a.val = d.val+1
        omega
    · simp
  · rw [if_neg h]
    symm
    exact homogeneous_support (dCyc_graded i W.property d.val) (by rwa [unitWeight])

/-- The displayed derivative comparison is compatible with the actual
jet multiplication by an augmented direction. -/
theorem derivative_cut_stable_after_left_mul (i : X) (W : WordSeries k X)
    (n : ℕ) (A : augmented k X) :
    polyJet n (cat k X A.val (deriv k i (flatten (trunc (n+1) W)))) =
      jMul (polyJet n A.val) (trunc n (completedDeriv i W)) := by
  rw [polyJet_cat, polyJet_deriv_flat]

#print axioms polyJet_deriv_flat
#print axioms derivative_cut_stable_after_left_mul

end HigherReconstruction.Moser.InverseLimit
