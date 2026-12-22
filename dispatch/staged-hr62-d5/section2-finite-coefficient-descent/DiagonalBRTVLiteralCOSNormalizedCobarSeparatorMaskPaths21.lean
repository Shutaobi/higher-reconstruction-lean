import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSeparatorMask21

/-! With the original first interior position fixed, the two paths
that also insert a later separator have the same final mask and
opposite coefficients. The first-separator return has coefficient 1.
No identification of these paths with the actual differential is
assumed in these mask calculations. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation
variable {k : Type} [Field k] {J : ℤ → Type}

theorem normalizedCobMaskOffFirst_same21 (w : List (Sigma J)) (hw : 2 ≤ w.length)
    (M : NormalizedCobCutMask21 w) (i : NormalizedCobInterior21 w)
    (hi : i ≠ normalizedCobFirstCutIndex21 w hw) :
    (insert i M).erase (normalizedCobFirstCutIndex21 w hw) =
      insert i (M.erase (normalizedCobFirstCutIndex21 w hw)) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [hi]
  · simp [h]

theorem normalizedCobMaskOffFirst_opposite21 (w : List (Sigma J)) (hw : 2 ≤ w.length)
    (M : NormalizedCobCutMask21 w) (i : NormalizedCobInterior21 w)
    (hp : normalizedCobFirstCutIndex21 w hw ∈ M) (hi : i ≠ normalizedCobFirstCutIndex21 w hw) :
    normalizedCobMaskCutSign21 k w M i *
        normalizedCobMaskCutSign21 k w (insert i M) (normalizedCobFirstCutIndex21 w hw) +
      normalizedCobMaskCutSign21 k w M (normalizedCobFirstCutIndex21 w hw) *
        normalizedCobMaskCutSign21 k w (M.erase (normalizedCobFirstCutIndex21 w hw)) i = 0 := by
  have hi0 : 0 ≠ i.val := by
    intro h
    exact hi (Fin.ext h.symm)
  have hpi : normalizedCobFirstCutIndex21 w hw < i := by
    change 0 < i.val
    omega
  rw [normalizedCobMaskCutSign_erase21 (k:=k) M _ i hp hpi,
    normalizedCobMaskCutSign_first21 (k:=k) w hw (insert i M),
    normalizedCobMaskCutSign_first21 (k:=k) w hw M]
  ring

theorem normalizedCobMaskOffFirstPair_cancel21 {V : Type} [AddCommGroup V] [Module k V]
    (w : List (Sigma J)) (hw : 2 ≤ w.length) (M : NormalizedCobCutMask21 w)
    (i : NormalizedCobInterior21 w) (hp : normalizedCobFirstCutIndex21 w hw ∈ M)
    (hi : i ≠ normalizedCobFirstCutIndex21 w hw) (X : NormalizedCobCutMask21 w → V) :
    (normalizedCobMaskCutSign21 k w M i *
        normalizedCobMaskCutSign21 k w (insert i M) (normalizedCobFirstCutIndex21 w hw)) •
        X ((insert i M).erase (normalizedCobFirstCutIndex21 w hw)) +
      (normalizedCobMaskCutSign21 k w M (normalizedCobFirstCutIndex21 w hw) *
        normalizedCobMaskCutSign21 k w (M.erase (normalizedCobFirstCutIndex21 w hw)) i) •
        X (insert i (M.erase (normalizedCobFirstCutIndex21 w hw))) = 0 := by
  rw [normalizedCobMaskOffFirst_same21 w hw M i hi,← add_smul,
    normalizedCobMaskOffFirst_opposite21 w hw M i hp hi,zero_smul]

theorem normalizedCobMaskFirstWeight_one21 (w : List (Sigma J)) (hw : 2 ≤ w.length)
    (M N : NormalizedCobCutMask21 w) :
    normalizedCobMaskCutSign21 k w M (normalizedCobFirstCutIndex21 w hw) *
      normalizedCobMaskCutSign21 k w N (normalizedCobFirstCutIndex21 w hw) = 1 := by
  rw [normalizedCobMaskCutSign_first21 (k:=k) w hw M,normalizedCobMaskCutSign_first21 (k:=k) w hw N]
  have h := BarDesuspension.sign_smul_involutive (k:=k) (degree (susp J) (w.take 1)+1) (1:k)
  simpa only [smul_eq_mul,mul_one] using h

theorem normalizedCobMaskFirst_insertErase21 (w : List (Sigma J)) (hw : 2 ≤ w.length)
    (M : NormalizedCobCutMask21 w) (hp : normalizedCobFirstCutIndex21 w hw ∉ M) :
    (insert (normalizedCobFirstCutIndex21 w hw) M).erase (normalizedCobFirstCutIndex21 w hw) = M := by
  ext j
  by_cases h : j = normalizedCobFirstCutIndex21 w hw
  · subst j
    simp [hp]
  · simp [h]

theorem normalizedCobMaskFirst_eraseInsert21 (w : List (Sigma J)) (hw : 2 ≤ w.length)
    (M : NormalizedCobCutMask21 w) (hp : normalizedCobFirstCutIndex21 w hw ∈ M) :
    insert (normalizedCobFirstCutIndex21 w hw) (M.erase (normalizedCobFirstCutIndex21 w hw)) = M := by
  ext j
  by_cases h : j = normalizedCobFirstCutIndex21 w hw
  · subst j
    simp [hp]
  · simp [h]

#print axioms normalizedCobMaskOffFirst_same21
#print axioms normalizedCobMaskOffFirst_opposite21
#print axioms normalizedCobMaskOffFirstPair_cancel21
#print axioms normalizedCobMaskFirstWeight_one21
#print axioms normalizedCobMaskFirst_insertErase21
#print axioms normalizedCobMaskFirst_eraseInsert21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
