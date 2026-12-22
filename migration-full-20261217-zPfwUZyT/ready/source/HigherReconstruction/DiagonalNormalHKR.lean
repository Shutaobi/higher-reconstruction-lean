import HigherReconstruction.DiagonalNormalFormula
import HigherReconstruction.ContactHKRCorrectedBoundary
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

open HigherReconstruction.ContactFormal.HKR
variable {C : Type} [Fintype C] [DecidableEq C]

omit [Fintype C] [DecidableEq C] in
theorem faces_reindexed [CharZero k] (e : C → ℤ) (v : C → A) (w : Fin (n+1) → C)
    (π : Equiv.Perm (Fin (n+1))) :
    faces (k:=k) ((e ∘ w) ∘ π) ((v ∘ w) ∘ π) = prefixBoundary e v w π := by
  rw [faces,prefixBoundary]
  congr 1
  · exact sum_congr rfl fun i _ => signed_eval _ _ π i

theorem delta_divided [CharZero k] (P : Pieces k A) (e : C → ℤ) (v : C → A)
    (hv : ∀ c, v c ∈ P.G (e c)) (w : Fin (n+1) → C) :
    delta P.sign n (outer 1 (divided w v) 1) =
      (divisor (k:=k) (countColor w))⁻¹ •
        ∑ π : Equiv.Perm (Fin (n+1)), prefixBoundary e v w π := by
  change ((delta P.sign n).comp (outerSlot 1 1)) (divided w v) = _
  rw [divided_eval]
  congr 1
  refine sum_congr rfl fun π _ => ?_
  exact (P.pure ((e ∘ w) ∘ π) ((v ∘ w) ∘ π) (fun i => hv (w (π i)))).trans
    (faces_reindexed e v w π)

#print axioms faces_reindexed
#print axioms delta_divided
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
