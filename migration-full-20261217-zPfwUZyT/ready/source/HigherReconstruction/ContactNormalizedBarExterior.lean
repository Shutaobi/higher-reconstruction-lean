import HigherReconstruction.ContactNormalizedBarFaces

/-! In a genuine exterior algebra the normalized divided word has the
actual outer-tensor boundary obtained by signed adjacent cancellation.
The maps evaluated here are the displayed homogeneous faces; a globally
defined square-zero differential on all normalized tensors is separate. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar

open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
  HigherReconstruction.ContactFormal.BarAdjacent

variable {k V C : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  [Fintype C] [DecidableEq C]

theorem exterior_eval_divided_boundary {n : ℕ} (v : C → V) (color : Fin (n+1) → C) :
    (divisor (k:=k) (countColor color))⁻¹ •
      (∑ σ : Equiv.Perm (Fin (n+1)),
        evalBoundary (fun _ => 1) (ExteriorAlgebra.ι k ∘ v) color σ) =
    (∑ c : C, weightedRest (k:=k) color (leftFace (k:=k) (ExteriorAlgebra.ι k ∘ v)) c) -
      (∑ c : C, weightedRest (k:=k) color (rightFace (k:=k) (ExteriorAlgebra.ι k ∘ v)) c) := by
  apply eval_divided_boundary _ _ _ ?_ (fun _ _ _ => Or.inl (by decide))
  intro a b _
  have e := eq_neg_of_add_eq_zero_right
    (ExteriorAlgebra.ι_add_mul_swap (R:=k) (v (color a)) (v (color b)))
  simpa [parity, Function.comp_def] using e

#print axioms exterior_eval_divided_boundary
end HigherReconstruction.ContactFormal.NormalizedBar
