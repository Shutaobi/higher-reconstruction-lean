import HigherReconstruction.DiagonalNormalScalarSlice
import HigherReconstruction.HHAngularTargetIso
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

/-- A signed HKR restriction computes the actual every-tail quasi-isomorphism
in the same Array coordinates as the MC equations. Only identification
of the first Taylor coefficient with the displayed word map is needed. -/
theorem actual_tailQuasi (hU : ∀ r : ℤ, 1≤r → ∀ (d : ℤ) (x : Weight.space k I W (d-1) r),
      U (d-1) x.val = (signedIso B W r d ((tailFirst B W r).app d (cutEquiv z W r d x))).val) :
    TailQuasi B W U :=
  throughSigned B z W U (signedIso B W) (signedIso_diff B W) hU

theorem first_array_at {r d : ℤ} (x : Weight.space k I W (d-1) r)
    (w : Fin n → B.S × ℤ) (j : B.S × ℤ) :
    (signedIso B W r d ((tailFirst B W r).app d (cutEquiv z W r d x))).val (List.ofFn w) j =
      koszulSign k d * B.basic.repr
        ((CF.signedSection B d ((cutEquiv z W r d x (Taylor.changeExt B (List.ofFn w) j)).val n)).val
          (letterTensor (B.basic ∘ w))) j := by
  rw [signedIso_at]
  let α := Taylor.changeExt B (List.ofFn w) j
  let a := cutEquiv z W r d x α
  change koszulSign k d * B.basic.repr
    ((readLarge (regular (evenBar k I)) d (chooseFirst B d a.val) n).val (letterTensor (B.basic ∘ w))) j = _
  rw [read_choice]
  rfl

theorem first_scalar :
    (signedIso B M 1 2 ((tailFirst B M 1).app 2 (cutEquiv z M 1 2 (scalarIn hM f hf)))).val =
      HigherReconstruction.Characteristic.Unfold.lift false B.g B.g 1 (CF.firstRow B f) := by
  funext v
  induction v using List.ofFnRec with
  | h n w =>
    apply Finsupp.ext
    intro j
    rw [first_array_at,show koszulSign k 2 = 1 by simp [koszulSign],one_mul]
    exact scalar_read B z hM f hf w j

#print axioms actual_tailQuasi
#print axioms first_array_at
#print axioms first_scalar

end Cut
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
