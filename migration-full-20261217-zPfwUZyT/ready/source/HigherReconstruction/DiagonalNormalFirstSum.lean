import HigherReconstruction.DiagonalNormalFilteredFirst
import HigherReconstruction.DiagonalNormalEulerMonomial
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

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

open Small HigherReconstruction.DiagonalTower
namespace Cut
variable {α : ℤ} {s : Set ℤ}

open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal

open HigherReconstruction.ContactFormal.Series (Poly)
open HigherReconstruction.OddRoof.DiscChart.Weight (Labels)
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cutEquiv)
variable (B : Palette k I) (z : Labels I) (W : ℕ) (U : ℤ → Poly k I → Arrays B)

open HigherReconstruction.OddRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.DiscChart.Weight.CellLink (cut_scalar scalarIn)
variable {M : ℕ} (hM : 3 < M) (f : MvPowerSeries I k)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open CF.Array

open Weight.CellLink (joint joint_eq basisKey component orient key vector)

/-- The exact first Taylor coefficient is a finite sum on each word,
with no uniform arity cutoff and no residual suspension-sign multiplier. -/
theorem firstPiece_sum (x : Weight.space k I W (d-1) r) (w : Fin n → B.S × ℤ) :
    firstPiece B z W r d x (List.ofFn w) = firstSum B z d x.val w := by
  apply Finsupp.ext
  intro j
  exact (first_array_at B z W x w j).trans (first_expand B z W x w j)

theorem actual_tailQuasi_sum
    (hU : ∀ (d : ℤ) (x : Weight.space k I W (d-1) 1) {n : ℕ} (w : Fin n → B.S × ℤ),
      U (d-1) x.val (List.ofFn w) = firstSum B z d x.val w) :
    TailQuasi B W U := by
  apply actual_tailQuasi_one B z W U
  intro d x
  funext v
  induction v using List.ofFnRec with
  | h n w => exact (hU d x w).trans (firstPiece_sum B z W x w).symm

theorem actualFirst_sum (hr : 1 ≤ r) (x : Weight.space k I W (d-1) r) (w : Fin n → B.S × ℤ) :
    actualFirst B z W (d-1) x.val (List.ofFn w) = firstSum B z d x.val w := by
  rw [actualFirst_at B z W hr x,firstPiece_sum]

theorem first_monomial (m : Cell I n) (b : ℤ × Finset I) (t : k)
    (h : Weight.deg (key m b).s (key m b).r = d-1)
    (hw : 1 ≤ Weight.wt W (key m b))
    (w : Fin n → B.S × ℤ) :
    actualFirst B z W (d-1) (keyAtom (key m b) t) (List.ofFn w) =
      (Weight.χ k (reorderEuler z (key m b)) * t) • eulerTerm B z m b w := by
  let x : Weight.space k I W (d-1) 1 := ⟨_,keyAtom_mem W _ t h hw⟩
  exact (actualFirst_sum B z W le_rfl x w).trans (firstSum_single B z m b t h w)

theorem first_other {N : ℕ} (l : Cell I N) (b : ℤ × Finset I) (t : k)
    (h : Weight.deg (key l b).s (key l b).r = d-1)
    (hw : 1 ≤ Weight.wt W (key l b)) (ne : n ≠ N) (w : Fin n → B.S × ℤ) :
    actualFirst B z W (d-1) (keyAtom (key l b) t) (List.ofFn w) = 0 := by
  let x : Weight.space k I W (d-1) 1 := ⟨_,keyAtom_mem W _ t h hw⟩
  exact (actualFirst_sum B z W le_rfl x w).trans (firstSum_other B z l b t ne w)

#print axioms firstPiece_sum
#print axioms actual_tailQuasi_sum
#print axioms actualFirst_sum
#print axioms first_monomial
#print axioms first_other

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
