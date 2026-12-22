import HigherReconstruction.HHAngularTargetIso

/-! Suspend the original E₀ differential with exactly the sign already
used by the cylinder's array coordinates, before restricting any cut. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem actualEvenSignedLettersDiff31 (d : ℤ) (f : Cut.Forms k I d) :
    koszulSign k (d+1) • (letters P (d+1) ((ordinaryHH k I).d d f)).val =
      dAt P .even (d-1) (koszulSign k d • (letters P d f).val) := by
  let z : Arrays P := (letters P d f).val
  let L : Module.End k (Arrays P) := dAt P .even (d-1)
  have h₁ : (letters P (d+1) ((ordinaryHH k I).d d f)).val = -(L z) :=
    letters_diff P d f
  have h₂ : koszulSign k (d+1) = -koszulSign k d := (neg_sign (k:=k) d).symm
  rw [h₁,h₂]
  change (-koszulSign k d) • (-L z) = L (koszulSign k d • z)
  rw [neg_smul,smul_neg,neg_neg,L.map_smul]

#print axioms actualEvenSignedLettersDiff31
end HigherReconstruction.ContactFormal.HKR.CF.Array
