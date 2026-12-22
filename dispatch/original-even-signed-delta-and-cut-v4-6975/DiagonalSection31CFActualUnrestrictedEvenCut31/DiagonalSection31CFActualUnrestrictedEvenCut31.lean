import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenSliceEquiv31
import HigherReconstruction.DiagonalSection31CFActualKoszulPhaseLinearEquiv31
import HigherReconstruction.DiagonalSection31CFActualEvenSignedLettersDiff31

/-! The native sign converts the actual full ordinary cochain
differential on this cut to the one on original Laurent words. -/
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

def evenSliceSigned31 (d a e : ℤ) : Cut.targetPart k I e ({a} : Set ℤ) d ≃ₗ[k]
    unrestrictedEvenSlice31 P d a e :=
  (evenSliceCutEquiv31 P d a e).trans
    (actualKoszulPhaseLinearEquiv31 (k:=k) (V:=unrestrictedEvenSlice31 P d a e) d)

theorem evenSliceSigned_val31 (d a e : ℤ)
    (f : Cut.targetPart k I e ({a} : Set ℤ) d) :
    (evenSliceSigned31 P d a e f).val = koszulSign k d • (letters P d f.val).val := by
  change (actualKoszulPhaseLinearEquiv31 (k:=k) d (evenSliceCutEquiv31 P d a e f)).val = _
  rw [actualKoszulPhaseLinearEquiv_at31,Submodule.coe_smul_of_tower,evenSliceCutEquiv_val31]

theorem evenSliceSigned_diff31 (d a e : ℤ) (f : (Cut.target k I e ({a} : Set ℤ)).X d) :
    (evenSliceSigned31 P (d+1) a e ((Cut.target k I e ({a} : Set ℤ)).d d f)).val =
      dAt P .even (d-1) (evenSliceSigned31 P d a e f).val := by
  rw [evenSliceSigned_val31,evenSliceSigned_val31]
  change koszulSign k (d+1) • (letters P (d+1) ((ordinaryHH k I).d d f.val)).val =
    dAt P .even (d-1) (koszulSign k d • (letters P d f.val).val)
  exact actualEvenSignedLettersDiff31 P d f.val

#print axioms evenSliceSigned_val31
#print axioms evenSliceSigned_diff31
end HigherReconstruction.ContactFormal.HKR.CF.Array
