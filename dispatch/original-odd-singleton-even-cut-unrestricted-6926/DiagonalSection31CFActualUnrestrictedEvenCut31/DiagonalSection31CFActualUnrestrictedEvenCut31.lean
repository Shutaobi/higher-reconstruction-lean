import HigherReconstruction.DiagonalSection31CFActualUnrestrictedEvenCutSupport31

/-! A signed, degreewise linear equivalence between one old ordinary
cut and the exact full algebraic even Hochschild word slice. Exterior
change and internal change are fixed, while arity increases by one. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.BarTriangular
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

def unrestrictedEvenSlice31 (d a e : ℤ) : Submodule k (Arrays P) :=
  (evenC P (d-1)) ⊓ {
    carrier := {f | Taylor.Prism.Slice P false (d-a) a e f}
    zero_mem' := by
      intro w z hz
      rw [Pi.zero_apply,Finsupp.support_zero] at hz
      exact (Finset.notMem_empty z hz).elim
    add_mem' := fun h₁ h₂ => slice_sum P h₁ h₂
    smul_mem' := fun _ hf w z hz => hf w z (Finsupp.support_smul hz) }

abbrev evenSliceCutEquiv31 (d a e : ℤ) :
    Cut.targetPart k I e ({a} : Set ℤ) d ≃ₗ[k] unrestrictedEvenSlice31 P d a e where
  toFun f := ⟨(letters P d f.val).val,(letters P d f.val).property,
    (unrestrictedLettersCut_iff31 P d a e f.val).mp f.property⟩
  invFun f := ⟨(letters P d).symm ⟨f.val,f.property.1⟩,by
    apply (unrestrictedLettersCut_iff31 P d a e _).mpr
    rw [LinearEquiv.apply_symm_apply]
    exact f.property.2⟩
  left_inv f := by
    apply Subtype.ext
    exact (letters P d).symm_apply_apply f.val
  right_inv f := by
    apply Subtype.ext
    exact congrArg Subtype.val ((letters P d).apply_symm_apply ⟨f.val,f.property.1⟩)
  map_add' f g := by
    apply Subtype.ext
    change (letters P d (f.val+g.val)).val = _
    rw [map_add]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    change (letters P d (c • f.val)).val = _
    rw [map_smul]
    rfl

def evenSliceSigned31 (d a e : ℤ) : Cut.targetPart k I e ({a} : Set ℤ) d ≃ₗ[k]
    unrestrictedEvenSlice31 P d a e where
  toFun f := koszulSign k d • evenSliceCutEquiv31 P d a e f
  invFun f := koszulSign k d • (evenSliceCutEquiv31 P d a e).symm f
  left_inv f := by
    rw [map_smul,LinearEquiv.symm_apply_apply]
    exact sign_smul_involutive (k:=k) d f
  right_inv f := by
    rw [map_smul,LinearEquiv.apply_symm_apply]
    exact sign_smul_involutive (k:=k) d f
  map_add' f g := by
    change koszulSign k d • (evenSliceCutEquiv31 P d a e (f+g)) =
      koszulSign k d • (evenSliceCutEquiv31 P d a e f) +
        koszulSign k d • (evenSliceCutEquiv31 P d a e g)
    rw [map_add,smul_add]
  map_smul' c f := by
    change koszulSign k d • (evenSliceCutEquiv31 P d a e (c • f)) =
      c • (koszulSign k d • (evenSliceCutEquiv31 P d a e f))
    rw [map_smul,smul_comm]

theorem evenSliceSigned_diff31 (d a e : ℤ) (f : (Cut.target k I e ({a} : Set ℤ)).X d) :
    (evenSliceSigned31 P (d+1) a e ((Cut.target k I e ({a} : Set ℤ)).d d f)).val =
      dAt P .even (d-1) (evenSliceSigned31 P d a e f).val := by
  change koszulSign k (d+1) • (letters P (d+1) ((ordinaryHH k I).d d f.val)).val =
    dAt P .even (d-1) (koszulSign k d • (letters P d f.val).val)
  rw [letters_diff,← neg_sign,neg_smul,smul_neg,neg_neg,map_smul]

#print axioms evenSliceCutEquiv31
#print axioms evenSliceSigned31
#print axioms evenSliceSigned_diff31
end HigherReconstruction.ContactFormal.HKR.CF.Array
