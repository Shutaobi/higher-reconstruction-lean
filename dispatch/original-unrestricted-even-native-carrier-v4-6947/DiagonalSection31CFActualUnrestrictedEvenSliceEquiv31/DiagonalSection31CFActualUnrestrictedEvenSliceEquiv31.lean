import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenSliceFacade31
import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenCutSupport31

/-! Restrict the checked original linear equivalence `letters`
using its exact support iff, rather than re-elaborating its whole basis. -/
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

def evenSliceCutEquiv31 (d a e : ℤ) :
    Cut.targetPart k I e ({a} : Set ℤ) d ≃ₗ[k] unrestrictedEvenSlice31 P d a e := by
  let S := Cut.targetPart k I e ({a} : Set ℤ) d
  let T := unrestrictedEvenSlice31 P d a e
  let E : Cut.Forms k I d ≃ₗ[k] evenC P (d-1) := letters P d
  let L : S →ₗ[k] T := LinearMap.codRestrict T (((evenC P (d-1)).subtype.comp E.toLinearMap).comp S.subtype)
    (fun f => (unrestrictedEvenSlice_membership31 P d a e _).mpr
      ⟨(E f.val).property,(unrestrictedLettersCut_iff31 P d a e f.val).mp f.property⟩)
  have hL (f : S) : (L f).val = (E f.val).val := rfl
  refine LinearEquiv.ofBijective L ⟨?_,?_⟩
  · intro f g h
    apply Subtype.ext
    apply E.injective
    apply Subtype.ext
    exact (hL f).symm.trans ((congrArg Subtype.val h).trans (hL g))
  · intro f
    obtain ⟨hE,hSlice⟩ := (unrestrictedEvenSlice_membership31 P d a e f.val).mp f.property
    let b : evenC P (d-1) := ⟨f.val,hE⟩
    let x := E.symm b
    have hx : E x = b := E.apply_symm_apply b
    have hm : x ∈ S := by
      apply (unrestrictedLettersCut_iff31 P d a e x).mpr
      change HigherReconstruction.OddRoof.Taylor.Prism.Slice P false (d-a) a e (E x).val
      rw [hx]
      exact hSlice
    refine ⟨⟨x,hm⟩,Subtype.ext ?_⟩
    rw [hL,hx]
    rfl

theorem evenSliceCutEquiv_val31 (d a e : ℤ)
    (f : Cut.targetPart k I e ({a} : Set ℤ) d) :
    (evenSliceCutEquiv31 P d a e f).val = (letters P d f.val).val := rfl

#print axioms evenSliceCutEquiv_val31
end HigherReconstruction.ContactFormal.HKR.CF.Array
