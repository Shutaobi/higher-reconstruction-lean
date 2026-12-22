import D5GeoKMUniversalOriginalVFrameCutCover
import D5GeoKMOriginalResidualAmbientFlipXor

/-! The original v-side dense graph read in every literal residual frame,
on its prescribed principal localization and on every larger common
localization. The equality on arbitrary f,g is the literal partial
projective switch on the differing slots, not an indirect identification
through a named pivot. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual

open W4Universal OriginalRatioAmbient
open scoped BigOperators
universe u

def originalVFrameDiff (f g : Fin 4 → Bool) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => f j ≠ g j)

theorem originalVFrameDiff_mem (f g : Fin 4 → Bool) (j : Fin 4) :
    j ∈ originalVFrameDiff f g ↔ f j ≠ g j := by
  simp only [originalVFrameDiff, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem originalVBoolDiff_xor :
    ∀ a b c : Bool, ((a ≠ b ∧ ¬ (b ≠ c)) ∨ (b ≠ c ∧ ¬ (a ≠ b))) ↔ a ≠ c := by decide

theorem originalVFrameDiff_xor (f g h : Fin 4 → Bool) :
    switchXor (originalVFrameDiff f g) (originalVFrameDiff g h) = originalVFrameDiff f h := by
  apply Finset.ext
  intro j
  simp only [mem_switchXor, originalVFrameDiff_mem]
  exact originalVBoolDiff_xor (f j) (g j) (h j)

variable (K : Type u) [Field K]

theorem originalVArbitraryFrame_fixed (f g : Fin 4 → Bool) (j : Fin 4) (h : j ∉ originalVFrameDiff f g) :
    actualOriginalVFrameVar K f j = actualOriginalVFrameVar K g j := by
  have he : f j = g j := not_not.mp (fun hm => h ((originalVFrameDiff_mem f g j).mpr hm))
  simp only [actualOriginalVFrameVar, he]

variable [CharZero K]

private theorem originalVArbitraryTailRatio_pair (j : Fin 4) :
    (gY K * oldInvSuffix K j.castSucc) * (gCoeff K (suffixAt K j.castSucc) * gInvY K) = 1 := by
  calc
    _ = (gY K * gInvY K) * (gCoeff K (suffixAt K j.castSucc) * oldInvSuffix K j.castSucc) := by
      ac_rfl
    _ = _ := by rw [universal_w4_old_dense_y_unit, oldSuffixMulInv, one_mul]

theorem originalVArbitraryFrame_flip (f g : Fin 4 → Bool) (j : Fin 4)
    (h : j ∈ originalVFrameDiff f g) :
    actualOriginalVFrameVar K f j * actualOriginalVFrameVar K g j = 1 := by
  have he := (originalVFrameDiff_mem f g j).mp h
  by_cases hf : f j = true
  · have hg : g j ≠ true := fun e => he (hf.trans e.symm)
    simp only [actualOriginalVFrameVar, if_pos hf, if_neg hg]
    exact (mul_comm _ _).trans (originalVArbitraryTailRatio_pair K j)
  · have hf' : f j = false := Bool.eq_false_iff.mpr hf
    have hg : g j = true := Bool.ne_false_iff.mp (fun e => he (hf'.trans e.symm))
    simp only [actualOriginalVFrameVar, if_neg hf, if_pos hg]
    exact originalVArbitraryTailRatio_pair K j

private def originalVFrameCompl (f : Fin 4 → Bool) : Fin 4 → Bool := fun j => !(f j)

private theorem originalVFrameCompl_mem (f : Fin 4 → Bool) (j : Fin 4) :
    j ∈ originalVFrameDiff f (originalVFrameCompl f) := by
  apply (originalVFrameDiff_mem f (originalVFrameCompl f) j).mpr
  cases h : f j <;> simp [originalVFrameCompl, h]

private theorem originalVActualFrame_den_mul_inverse (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    actualOriginalVFrameRead K f (switchDenominator K J) *
      (∏ j ∈ J, actualOriginalVFrameVar K (originalVFrameCompl f) j) = 1 := by
  simp only [switchDenominator, actualOriginalVFrameRead, map_prod, MvPolynomial.eval₂Hom_X']
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  exact originalVArbitraryFrame_flip K f (originalVFrameCompl f) j (originalVFrameCompl_mem f j)

private theorem originalVActualFrame_den_isUnit (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    IsUnit (actualOriginalVFrameRead K f (switchDenominator K J)) :=
  isUnit_of_mul_eq_one _ _ (originalVActualFrame_den_mul_inverse K f J)

def originalVActualFrameLocalizedRead (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    AmbientOverlap K J →+* OldVDense K :=
  IsLocalization.Away.lift (S := AmbientOverlap K J) (g := actualOriginalVFrameRead K f)
    (switchDenominator K J) (originalVActualFrame_den_isUnit K f J)

theorem originalVActualFrameLocalizedRead_original (f : Fin 4 → Bool) (J : Finset (Fin 4)) (a : Ambient K) :
    originalVActualFrameLocalizedRead K f J (ambientOpen K J a) = actualOriginalVFrameRead K f a :=
  IsLocalization.Away.lift_eq (S := AmbientOverlap K J) (g := actualOriginalVFrameRead K f)
    (switchDenominator K J) (originalVActualFrame_den_isUnit K f J) a

theorem originalVActualFrameLocalizedRead_C (f : Fin 4 → Bool) (J : Finset (Fin 4)) (a : OldVChart K) :
    originalVActualFrameLocalizedRead K f J (ambientOpen K J (MvPolynomial.C a)) = oldVOpen K a :=
  (originalVActualFrameLocalizedRead_original K f J _).trans (MvPolynomial.eval₂Hom_C _ _ _)

theorem originalVActualFrameLocalizedRead_X (f : Fin 4 → Bool) (J : Finset (Fin 4)) (j : Fin 4) :
    originalVActualFrameLocalizedRead K f J (ratioCoordinate K J j) = actualOriginalVFrameVar K f j :=
  (originalVActualFrameLocalizedRead_original K f J _).trans (MvPolynomial.eval₂Hom_X' _ _ _)

private theorem originalVActualFrameLocalizedRead_inverse (f g : Fin 4 → Bool) (J : Finset (Fin 4)) (j : Fin 4)
    (h : j ∈ originalVFrameDiff f g) (hJ : j ∈ J) :
    originalVActualFrameLocalizedRead K g J (inverseRatioCoordinate K J j) = actualOriginalVFrameVar K f j := by
  let x := actualOriginalVFrameVar K f j
  let y := actualOriginalVFrameVar K g j
  let z := originalVActualFrameLocalizedRead K g J (inverseRatioCoordinate K J j)
  have hx : x * y = 1 := originalVArbitraryFrame_flip K f g j h
  have hz : y * z = 1 := by
    have he := congrArg (originalVActualFrameLocalizedRead K g J) (ratioCoordinate_mul_inverse K J j hJ)
    change originalVActualFrameLocalizedRead K g J (ratioCoordinate K J j * inverseRatioCoordinate K J j) =
      originalVActualFrameLocalizedRead K g J 1 at he
    rw [map_mul, map_one, originalVActualFrameLocalizedRead_X] at he
    exact he
  change z = x
  calc
    _ = (x * y) * z := by rw [hx, one_mul]
    _ = x * (y * z) := mul_assoc _ _ _
    _ = _ := by rw [hz, mul_one]

theorem originalVActualFrameLocalizedRead_same_switch (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hL : originalVFrameDiff f g ⊆ J) :
    (originalVActualFrameLocalizedRead K g J).comp (partialAmbientSwitch K J (originalVFrameDiff f g)) =
      originalVActualFrameLocalizedRead K f J := by
  let L := originalVFrameDiff f g
  apply IsLocalization.ringHom_ext (Submonoid.powers (switchDenominator K J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change originalVActualFrameLocalizedRead K g J (partialAmbientSwitch K J L (ambientOpen K J (MvPolynomial.C a))) =
      originalVActualFrameLocalizedRead K f J (ambientOpen K J (MvPolynomial.C a))
    rw [partialAmbientSwitch_C, originalVActualFrameLocalizedRead_C, originalVActualFrameLocalizedRead_C]
  · intro j
    change originalVActualFrameLocalizedRead K g J (partialAmbientSwitch K J L (ratioCoordinate K J j)) =
      originalVActualFrameLocalizedRead K f J (ratioCoordinate K J j)
    rw [partialAmbientSwitch_ratio, partiallySwitchedCoordinate, originalVActualFrameLocalizedRead_X]
    by_cases hj : j ∈ L
    · rw [if_pos hj]
      exact originalVActualFrameLocalizedRead_inverse K f g J j hj (hL hj)
    · rw [if_neg hj, originalVActualFrameLocalizedRead_X]
      exact (originalVArbitraryFrame_fixed K f g j hj).symm

#print axioms originalVFrameDiff_xor
#print axioms originalVArbitraryFrame_flip
#print axioms originalVActualFrameLocalizedRead_original
#print axioms originalVActualFrameLocalizedRead_same_switch

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
