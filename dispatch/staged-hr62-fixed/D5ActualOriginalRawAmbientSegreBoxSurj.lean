import D5ActualOriginalRawAmbientSegreBoxRead

/-! Every standard affine Segre chart map on the exact original
raw ambient is surjective on rings. The actual first and four
residual coordinates come from the five single-flip ratios. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

open HROriginalKMRawOriginalBaseOverlap HROriginalKMOriginalRawAmbientDescriptors
open HROriginalRawAmbientFiveCoords HROriginalRawAmbientFiveEquiv HROriginalRawAmbientFiveFlip

universe u
variable (K : Type u) [Field K]

local instance originalRawSegreSurjAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

private def originalRawMarkedFiveToSegreBox (a : RawOriginalProjectiveFrame) :
    RawMarkedFive K →+* OriginalRawSegreBoxRing K a :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.X (originalRawSegreSingleFlip a j))

theorem originalRawSegreBoxRead_comp_markedFive (a : RawOriginalProjectiveFrame) :
    (originalRawSegreBoxRead K a).comp (originalRawMarkedFiveToSegreBox K a) =
      (originalRawAmbientMarkedFiveEquiv K).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change originalRawSegreBoxRead K a (originalRawMarkedFiveToSegreBox K a (MvPolynomial.C c)) =
      originalRawAmbientMarkedFiveEquiv K (MvPolynomial.C c)
    rw [originalRawMarkedFiveToSegreBox, MvPolynomial.eval₂Hom_C, originalRawSegreBoxRead_C,
      originalRawAmbientMarkedFive_base]
  · intro j
    change originalRawSegreBoxRead K a (originalRawMarkedFiveToSegreBox K a (MvPolynomial.X j)) =
      originalRawAmbientMarkedFiveEquiv K (MvPolynomial.X j)
    rw [originalRawMarkedFiveToSegreBox, MvPolynomial.eval₂Hom_X', originalRawSegreBoxRead_singleFlip,
      ambientMarkedSlot_reads]

theorem originalRawSegreBoxRead_surjective (a : RawOriginalProjectiveFrame) :
    Function.Surjective (originalRawSegreBoxRead K a) := by
  intro x
  let e := originalRawAmbientMarkedFiveEquiv K
  refine ⟨originalRawMarkedFiveToSegreBox K a (e.symm x), ?_⟩
  have hx := DFunLike.congr_fun (originalRawSegreBoxRead_comp_markedFive K a) (e.symm x)
  change originalRawSegreBoxRead K a (originalRawMarkedFiveToSegreBox K a (e.symm x)) =
    e (e.symm x) at hx
  exact hx.trans (e.apply_symm_apply x)

#print axioms originalRawSegreBoxRead_comp_markedFive
#print axioms originalRawSegreBoxRead_surjective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
end
