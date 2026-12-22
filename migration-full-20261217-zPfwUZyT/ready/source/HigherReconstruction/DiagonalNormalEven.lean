import HigherReconstruction.DiagonalNormalHKR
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
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.FormalDiagonalHessian

variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

def evenBar (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :
    Pieces k (Exterior k I) where
  G := piece k I
  direct := internal
  unit := piece_one
  times := piece_mul

theorem even_axis (c : Option I) : axis k c ∈ (evenBar k I).G (axisDegree c) := by
  cases c with
  | none =>
    exact piece_laurent (HigherReconstruction.DiagonalWeights.Mono.single 1 1 (n:=2) (by decide))
  | some i => exact theta_one i

theorem even_delta (word : Fin (n+1) → Option I)
    (h : ∀ a b, word a = none → word b = none → a = b) :
    delta (evenBar k I).sign n (outer 1 (divided word (axis k)) 1) =
      (∑ c : Option I, weightedRest (k:=k) word (leftFace (k:=k) (axis k)) c) -
      (∑ c : Option I, prefixWeight (k:=k) word axisDegree c •
        weightedRest (k:=k) word (rightFace (axis k)) c) := by
  rw [delta_divided (evenBar k I) axisDegree (axis k) even_axis,
    actual_even_prefix_boundary word h]

#print axioms even_axis
#print axioms even_delta
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
