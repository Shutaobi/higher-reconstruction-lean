import HigherReconstruction.HRFormsFiniteCuts
import HigherReconstruction.HRFormsMCModel

/-! Naturality of the literal completed tensor presentation at arbitrary
simplex dimension. These are the actual Sullivan-form pullbacks on
the same exterior degrees and coefficient windows. This constructs
neither a filtered Lie quasi-isomorphism nor its simplicial inverse. -/
noncomputable section
namespace HigherReconstruction.HRForms.Ops
open scoped TensorProduct
variable {k : Type} [Field k] [CharZero k] (A : Ops k) {n l : ℕ}

theorem completed_restrict_at31 (θ : Fin (l+1) → Fin (n+1))
    (x : A.Zero n) (m : ℕ) (a : Fin (l+1)) :
    (A.completed l (A.restrict θ x)).val m a =
      (pullPiece k θ (a.val:ℤ)).lTensor ((A.D (-(a.val:ℤ)+1)).G m)
        (if h : a.val<n+1 then (A.completed n x).val m ⟨a.val,h⟩ else 0) := by
  rw [A.completed_at (A.restrict θ x) m a, restrict, changeForm_at]
  by_cases hn : a.val<n+1
  · rw [dif_pos hn, A.completed_at x m (⟨a.val,hn⟩ : Fin (n+1))]
  · rw [dif_neg hn]
    have hz : x a.val = 0 := A.high_slot x a.val (by omega)
    rw [hz]
    exact map_zero _

#print axioms completed_restrict_at31
end HigherReconstruction.HRForms.Ops
end
