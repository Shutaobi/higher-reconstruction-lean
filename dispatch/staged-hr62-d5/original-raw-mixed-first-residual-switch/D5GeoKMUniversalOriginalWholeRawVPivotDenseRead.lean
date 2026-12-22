import D5GeoKMUniversalOriginalWholeRawVPivotDenseMap

/-! The pivot map's action on raw representatives, with exact codomain
at each step. This leaf does not ask Lean to infer a quotient domain. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual OriginalRatioAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawVPivotReadsAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawVPivotReadsQuotRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))
local instance rawVPivotReadsStartRing (r : Fin 5) (J : Finset (Fin 4)) :
    CommRing (SwitchedPivot K r J) :=
  inferInstanceAs (CommRing (Localization.Away (pivotSwitchDenominator K r J)))
local instance rawVPivotReadsEndRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

theorem originalWholeRawVPivotToOldDense_reads (f : Fin 4 → Bool) (r : Fin 5)
    (a : FirstOriginalReciprocalRawFour K) :
    originalWholeRawVPivotToOldDense K f r
       (originalWholeRawVPivotRead K f r (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)) =
      firstOriginalVFrameCommon_read K f a := by
  let J := actualOriginalVChangingSlots f r
  let oldRead : SwitchedPivot K r J →+* OldVDenseU K := originalWholeRawVPivotToOldDense K f r
  let a₀ : ResidualAmbient K := firstVWholeRawFrameNormalizedMap K a
  let w : SwitchedPivot K r J := localizedAmbientPivotRead K r J (originalVFramePivotLocalizedAmbient K f r a₀)
  have h₁ : originalWholeRawVPivotRead K f r (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a) = w :=
    originalWholeRawVPivotRead_mk K f r a
  have h₂ : oldRead w = exactOldVDenseURead K (actualOriginalVFrameRead K f a₀) :=
    originalVPivotReadDense_onNormalized K f r a₀
  have h₃ : exactOldVDenseURead K (actualOriginalVFrameRead K f a₀) = firstOriginalVFrameCommon_read K f a :=
    DFunLike.congr_fun (firstVWholeRawDense_original_common K f) a
  exact (congrArg oldRead h₁).trans (h₂.trans h₃)

#print axioms originalWholeRawVPivotToOldDense_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
