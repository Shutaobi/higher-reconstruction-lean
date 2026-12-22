import HigherReconstruction.DiagonalNormalFormula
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

theorem start_eq (v : Fin (n+1) → A) : start (k:=k) v = leftEnd v := by
  simp only [start,term,leftEnd,deleteLetter,Fin.succAbove_zero]
  rfl

theorem tail_eq (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A) :
    rightEnd (k:=k) e v =
      parity k ((e (Fin.last n) - 1) * width (lead e)) • term 1 (lead v) (v (Fin.last n)) := by
  simp only [rightEnd,term,deleteLetter,Fin.succAbove_last]
  rfl

theorem corrected (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A) :
    faces (k:=k) e v = boundary e v + rightEnd e v - finish e v := by
  rw [faces,boundary,start_eq]
  abel

theorem agree_if (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A)
    (h : Even (e (Fin.last n)) ∨ Even (width (lead e))) :
    faces (k:=k) e v = boundary e v := by
  have H : Even ((e (Fin.last n)-1)*width (lead e)-width (lead e)) := by
    rw [show (e (Fin.last n)-1)*width (lead e)-width (lead e) =
      (e (Fin.last n)-2)*width (lead e) by ring]
    exact h.elim (fun a => (a.sub even_two).mul_right _) (fun a => a.mul_left _)
  have E : parity k ((e (Fin.last n)-1)*width (lead e)) = parity k (width (lead e)) := by
    rw [← sub_add_cancel ((e (Fin.last n)-1)*width (lead e)) (width (lead e)),parity_add]
    simp only [parity,H.neg_one_zpow,one_mul]
  rw [corrected,tail_eq,E,finish,add_sub_cancel_right]

namespace Pieces
variable (P : Pieces k A)

theorem actual_descended (e : Fin (n+1) → ℤ) (v : ∀ i, P.G (e i)) :
    delta P.sign n (term 1 (fun i => (v i).val) 1) =
      descended P.G P.unit e (PiTensorProduct.tprod k
        (fun i => (slotKernel P.G P.unit (e i)).mkQ (v i))) +
      rightEnd e (fun i => (v i).val) - finish e (fun i => (v i).val) := by
  rw [P.pure e _ (fun i => (v i).property),descended_word,corrected]

#print axioms corrected
#print axioms agree_if
#print axioms actual_descended
end Pieces
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
