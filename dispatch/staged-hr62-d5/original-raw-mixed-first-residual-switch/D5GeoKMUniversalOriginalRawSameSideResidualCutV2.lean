import D5GeoKMUniversalOriginalRawSameSideResidualDense
import D5GeoKMUniversalOriginalRawMixedFrameParityCocycle
import D5GeoKMLocalizedActualGraphCut

/-! Actual original same-side graph cuts on the common residual
localization only. The first ratio is not inverted. These local
quotients are the literal principal opens in the original u/v whole
raw graph cuts; all three transition paths use the same old dense ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem wholeRawSameSideDense_inverse (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4)) (j : Fin 4)
    (h : j ∈ originalVFrameDiff f g) (hJ : j ∈ J) :
    wholeRawSameSideDense K s g J (inverseCoordinate (FirstUProduct K) J j) =
      exactOldVDenseURead K (actualOriginalVFrameVar K f j) := by
  let R := FirstUProduct K
  let x := exactOldVDenseURead K (actualOriginalVFrameVar K f j)
  let y := exactOldVDenseURead K (actualOriginalVFrameVar K g j)
  let z := wholeRawSameSideDense K s g J (inverseCoordinate R J j)
  have hx : x * y = 1 := by
    have h' := congrArg (exactOldVDenseURead K) (originalVArbitraryFrame_flip K f g j h)
    change exactOldVDenseURead K (actualOriginalVFrameVar K f j * actualOriginalVFrameVar K g j) =
      exactOldVDenseURead K 1 at h'
    rw [map_mul, map_one] at h'
    exact h'
  have hz : y * z = 1 := by
    have h' := congrArg (wholeRawSameSideDense K s g J) (coordinate_mul_inverse R J j hJ)
    change wholeRawSameSideDense K s g J (coordinate R J j * inverseCoordinate R J j) =
      wholeRawSameSideDense K s g J 1 at h'
    rw [map_mul, map_one, wholeRawSameSideDense_coordinate] at h'
    exact h'
  change z = x
  calc
    _ = (x * y) * z := by rw [hx, one_mul]
    _ = x * (y * z) := mul_assoc _ _ _
    _ = _ := by rw [hz, mul_one]

theorem wholeRawSameSideDense_same_switch (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    (wholeRawSameSideDense K s g J).comp (partialSwitch (FirstUProduct K) J (originalVFrameDiff f g)) =
      wholeRawSameSideDense K s f J := by
  let R := FirstUProduct K
  let L := originalVFrameDiff f g
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change wholeRawSameSideDense K s g J (partialSwitch R J L (openRead R J (MvPolynomial.C a))) =
      wholeRawSameSideDense K s f J (openRead R J (MvPolynomial.C a))
    rw [partialSwitch_C, wholeRawSameSideDense_C, wholeRawSameSideDense_C]
  · intro j
    change wholeRawSameSideDense K s g J (partialSwitch R J L (coordinate R J j)) =
      wholeRawSameSideDense K s f J (coordinate R J j)
    rw [partialSwitch_coordinate, wholeRawSameSideDense_coordinate]
    by_cases hj : j ∈ L
    · rw [if_pos hj]
      exact wholeRawSameSideDense_inverse K s f g J j hj (h hj)
    · rw [if_neg hj, wholeRawSameSideDense_coordinate]
      exact congrArg (exactOldVDenseURead K) (originalVArbitraryFrame_fixed K f g j hj).symm

private theorem wholeRawSameSideDense_factors (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (wholeRawSameSideDense K s f J).comp
      (algebraMap (FirstOriginalReciprocalRawFour K) (WholeRawResidualAmbient K J)) =
      wholeRawSameSideBaseDense K s f :=
  RingHom.ext (wholeRawSameSideDense_original K s f J)

abbrev WholeRawSameSideCut (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :=
  ActualGraphCut.Cut (wholeRawSameSideDense K s f J)

def wholeRawSameSideCutPrincipalEquiv (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    WholeRawSameSideCut K s f J ≃+*
      ActualGraphCut.CutAway (wholeRawSameSideBaseDense K s f) (denominator (FirstUProduct K) J) :=
  ActualGraphCut.localAffineCutEquiv (wholeRawSameSideBaseDense K s f) (denominator (FirstUProduct K) J)
    (wholeRawSameSideDense K s f J) (wholeRawSameSideDense_factors K s f J)

theorem wholeRawSameSideCutPrincipalEquiv_mk (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstOriginalReciprocalRawFour K) :
    wholeRawSameSideCutPrincipalEquiv K s f J
      (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) (openRead (FirstUProduct K) J a)) =
      algebraMap (ActualGraphCut.Cut (wholeRawSameSideBaseDense K s f))
        (ActualGraphCut.CutAway (wholeRawSameSideBaseDense K s f) (denominator (FirstUProduct K) J))
        (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) a) :=
  ActualGraphCut.localAffineCutEquiv_original (wholeRawSameSideBaseDense K s f) (denominator (FirstUProduct K) J)
    (wholeRawSameSideDense K s f J) (wholeRawSameSideDense_factors K s f J) a

private def wholeRawPartialSwitchEquiv (J L : Finset (Fin 4)) (h : L ⊆ J) :
    WholeRawResidualAmbient K J ≃+* WholeRawResidualAmbient K J :=
  RingEquiv.ofRingHom (partialSwitch (FirstUProduct K) J L) (partialSwitch (FirstUProduct K) J L)
    (partialSwitch_involutive (FirstUProduct K) J L h) (partialSwitch_involutive (FirstUProduct K) J L h)

def wholeRawSameSideCutTransition (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    WholeRawSameSideCut K s f J ≃+* WholeRawSameSideCut K s g J :=
  ActualGraphCut.transportAffineCut (wholeRawSameSideDense K s f J) (wholeRawSameSideDense K s g J)
    (wholeRawPartialSwitchEquiv K J (originalVFrameDiff f g) h)
    (wholeRawSameSideDense_same_switch K s f g J h)

theorem wholeRawSameSideCutTransition_mk (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) (a : WholeRawResidualAmbient K J) :
    wholeRawSameSideCutTransition K s f g J h (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) a) =
      ActualGraphCut.cutRead (wholeRawSameSideDense K s g J)
        (partialSwitch (FirstUProduct K) J (originalVFrameDiff f g) a) :=
  ActualGraphCut.transportAffineCut_mk (wholeRawSameSideDense K s f J) (wholeRawSameSideDense K s g J)
    (wholeRawPartialSwitchEquiv K J (originalVFrameDiff f g) h)
    (wholeRawSameSideDense_same_switch K s f g J h) a

theorem wholeRawSameSideCut_cocycle (s : Bool) (f g h : Fin 4 → Bool) (J : Finset (Fin 4))
    (hfg : originalVFrameDiff f g ⊆ J) (hgh : originalVFrameDiff g h ⊆ J) (hfh : originalVFrameDiff f h ⊆ J) :
    (wholeRawSameSideCutTransition K s g h J hgh).toRingHom.comp
        (wholeRawSameSideCutTransition K s f g J hfg).toRingHom =
      (wholeRawSameSideCutTransition K s f h J hfh).toRingHom := by
  let R := FirstUProduct K
  let L := originalVFrameDiff f g
  let M := originalVFrameDiff g h
  let N := originalVFrameDiff f h
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change wholeRawSameSideCutTransition K s g h J hgh
      (wholeRawSameSideCutTransition K s f g J hfg
        (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) a)) =
    wholeRawSameSideCutTransition K s f h J hfh (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) a)
  rw [wholeRawSameSideCutTransition_mk K s f g J hfg, wholeRawSameSideCutTransition_mk K s g h J hgh,
    wholeRawSameSideCutTransition_mk K s f h J hfh]
  have he := DFunLike.congr_fun (partialSwitch_xor R J L M hfg) a
  change partialSwitch R J M (partialSwitch R J L a) = partialSwitch R J (slotsXor L M) a at he
  exact congrArg (ActualGraphCut.cutRead (wholeRawSameSideDense K s h J))
    (he.trans (congrArg (fun W => partialSwitch R J W a)
      (show slotsXor L M = N from originalVFrameDiff_xor f g h)))

#print axioms wholeRawSameSideDense_same_switch
#print axioms wholeRawSameSideCutPrincipalEquiv_mk
#print axioms wholeRawSameSideCutTransition_mk
#print axioms wholeRawSameSideCut_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
