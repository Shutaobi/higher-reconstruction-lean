import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenSliceEquiv31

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
    unrestrictedEvenSlice31 P d a e := by
  let E := evenSliceCutEquiv31 P d a e
  let L := koszulSign k d • E.toLinearMap
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro f g h
    apply E.injective
    change koszulSign k d • E f = koszulSign k d • E g at h
    have h' := congrArg (fun x : unrestrictedEvenSlice31 P d a e => koszulSign k d • x) h
    rwa [sign_smul_involutive,sign_smul_involutive] at h'
  · intro y
    refine ⟨E.symm (koszulSign k d • y),?_⟩
    change koszulSign k d • E (E.symm (koszulSign k d • y)) = _
    rw [LinearEquiv.apply_symm_apply,sign_smul_involutive]

theorem evenSliceSigned_val31 (d a e : ℤ)
    (f : Cut.targetPart k I e ({a} : Set ℤ) d) :
    (evenSliceSigned31 P d a e f).val = koszulSign k d • (letters P d f.val).val := by
  change koszulSign k d • (evenSliceCutEquiv31 P d a e f).val = _
  rw [evenSliceCutEquiv_val31]

theorem evenSliceSigned_diff31 (d a e : ℤ) (f : (Cut.target k I e ({a} : Set ℤ)).X d) :
    (evenSliceSigned31 P (d+1) a e ((Cut.target k I e ({a} : Set ℤ)).d d f)).val =
      dAt P .even (d-1) (evenSliceSigned31 P d a e f).val := by
  rw [evenSliceSigned_val31,evenSliceSigned_val31]
  change koszulSign k (d+1) • (letters P (d+1) ((ordinaryHH k I).d d f.val)).val =
    dAt P .even (d-1) (koszulSign k d • (letters P d f.val).val)
  rw [letters_diff,← neg_sign,neg_smul,smul_neg,neg_neg,map_smul]

#print axioms evenSliceSigned_val31
#print axioms evenSliceSigned_diff31
end HigherReconstruction.ContactFormal.HKR.CF.Array
