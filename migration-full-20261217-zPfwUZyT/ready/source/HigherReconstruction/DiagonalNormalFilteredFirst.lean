import HigherReconstruction.DiagonalNormalTailRows
import HigherReconstruction.DiagonalNormalActualTaylor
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

/-- On a fixed tail the map is linear, with the true suspended sign. -/
def firstPiece (r d : ℤ) : Weight.space k I W (d-1) r →ₗ[k] Arrays B :=
  (tail B .even W r (d-1)).subtype.comp ((signedIso B W r d).toLinearMap.comp
    (((tailFirst B W r).app d).comp (cutEquiv z W r d).toLinearMap))

theorem firstPiece_share {W' : ℕ} {r' : ℤ} (x : Weight.space k I W (d-1) r)
    (y : Weight.space k I W' (d-1) r') (e : x.val = y.val) :
    firstPiece B z W r d x = firstPiece B z W' r' d y := by
  funext v
  induction v using List.ofFnRec with
  | h n w =>
    apply Finsupp.ext
    intro j
    change (signedIso B W r d ((tailFirst B W r).app d (cutEquiv z W r d x))).val (List.ofFn w) j =
      (signedIso B W' r' d ((tailFirst B W' r').app d (cutEquiv z W' r' d y))).val (List.ofFn w) j
    rw [first_array_at,first_array_at,rows_share z W x y e]

/-- It suffices to match the first Taylor map once on the positive tail.
There is no hidden family of independent identifications on smaller tails. -/
theorem actual_tailQuasi_one
    (hU : ∀ (d : ℤ) (x : Weight.space k I W (d-1) 1),
      U (d-1) x.val = firstPiece B z W 1 d x) :
    TailQuasi B W U := by
  apply actual_tailQuasi B z W U
  intro r hr d x
  let y : Weight.space k I W (d-1) 1 := ⟨x.val,Weight.space_mono hr x.property⟩
  exact (hU d y).trans (firstPiece_share B z W y x rfl)

theorem actual_tailQuasi_words
    (hU : ∀ (d : ℤ) (x : Weight.space k I W (d-1) 1) {n : ℕ}
        (w : Fin n → B.S × ℤ) (j : B.S × ℤ),
      U (d-1) x.val (List.ofFn w) j =
        koszulSign k d * B.basic.repr
          ((CF.signedSection B d ((cutEquiv z W 1 d x (Taylor.changeExt B (List.ofFn w) j)).val n)).val
            (letterTensor (B.basic ∘ w))) j) :
    TailQuasi B W U := by
  apply actual_tailQuasi_one B z W U
  intro d x
  funext v
  induction v using List.ofFnRec with
  | h n w =>
    apply Finsupp.ext
    intro j
    exact (hU d x w j).trans (first_array_at B z W x w j).symm

/-- Extend on nonhomogeneous inputs by exactly selecting the positive
degree-p keys. This does not affect the operator on any positive tail. -/
def actualFirst (p : ℤ) : Poly k I →ₗ[k] Arrays B :=
  (firstPiece B z W 1 (p+1)).comp (upperSlice W (p+1-1) 1)

theorem actualFirst_at (hr : 1 ≤ r) (x : Weight.space k I W (d-1) r) :
    actualFirst B z W (d-1) x.val = firstPiece B z W r d x := by
  let y : Weight.space k I W (d-1) 1 := ⟨x.val,Weight.space_mono hr x.property⟩
  let F := fun e : ℤ => firstPiece B z W 1 e (upperSlice W (e-1) 1 x.val)
  have H : F (d-1+1) = F d := congrArg F (by omega)
  refine H.trans ?_
  dsimp only [F]
  rw [show upperSlice W (d-1) 1 x.val = y from upperSlice_mem W y]
  exact firstPiece_share B z W y x rfl

theorem actualFirst_quasi :
    TailQuasi B W (fun p => actualFirst B z W p) :=
  actual_tailQuasi_one B z W _ (fun _ x => actualFirst_at B z W le_rfl x)

theorem actualFirst_scalar :
    actualFirst B z M 1 (scalarIn hM f hf).val =
      HigherReconstruction.Characteristic.Unfold.lift false B.g B.g 1 (CF.firstRow B f) :=
  (actualFirst_at B z M (d:=2) le_rfl (scalarIn hM f hf)).trans (first_scalar B z hM f hf)

#print axioms firstPiece_share
#print axioms actual_tailQuasi_one
#print axioms actual_tailQuasi_words
#print axioms actualFirst_at
#print axioms actualFirst_quasi
#print axioms actualFirst_scalar

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
