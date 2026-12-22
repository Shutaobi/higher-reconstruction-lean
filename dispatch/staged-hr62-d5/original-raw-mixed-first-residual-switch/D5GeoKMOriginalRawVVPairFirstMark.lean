import D5GeoKMUniversalOriginalRawVVPairPivotCover
import D5GeoKMUniversalOriginalRawWholeFramesFirstRatioCut

/-! The two original whole v legs of a native common residual pair
read the identical original first ratio U in that *same* pair ring.
Consequently their first principal D(U) is precisely the same locus. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch HROriginalKMRawGraphPrincipalOpens
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawVVFirstMarkAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawVVFirstMarkPairRing (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K true f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K true f J))
local instance rawVVFirstMarkClosureRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

abbrev originalWholeRawV_U (f : Fin 4 → Bool) : OriginalRawFrameClosureRing K true f :=
  ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) (originalRawWholeFirstRatio K)

theorem originalRawVVPair_reads_same_U (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    originalRawVVPairRightRead K f g J h (originalWholeRawV_U K g) =
      rawSameSideFstRing K true f J (originalWholeRawV_U K f) := by
  let e := wholeRawSameSideCutTransition K true f g J h
  let a := firstFullWireRatio K
  apply e.injective
  change e (e.symm (rawSameSideFstRing K true g J
      (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K true g) (MvPolynomial.C a)))) =
    e (rawSameSideFstRing K true f J (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K true f) (MvPolynomial.C a)))
  rw [RingEquiv.apply_symm_apply, rawSameSideFstRing_mk K true f J, rawSameSideFstRing_mk K true g J]
  change _ = wholeRawSameSideCutTransition K true f g J h
    (ActualGraphCut.cutRead (wholeRawSameSideDense K true f J) (openRead (FirstUProduct K) J (MvPolynomial.C a)))
  rw [wholeRawSameSideCutTransition_mk K true f g J h, partialSwitch_C]

theorem originalRawVVPair_reads_same_U_pow (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) (n : ℕ) :
    originalRawVVPairRightRead K f g J h ((originalWholeRawV_U K g) ^ n) =
      rawSameSideFstRing K true f J ((originalWholeRawV_U K f) ^ n) := by
  rw [map_pow, map_pow, originalRawVVPair_reads_same_U]

theorem originalRawVVPair_U_nonvanishing (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) (p : PrimeSpectrum (WholeRawSameSideCut K true f J)) :
    PrimeSpectrum.comap (originalRawVVPairRightRead K f g J h) p ∈ PrimeSpectrum.basicOpen (originalWholeRawV_U K g) ↔
      PrimeSpectrum.comap (rawSameSideFstRing K true f J) p ∈ PrimeSpectrum.basicOpen (originalWholeRawV_U K f) := by
  simp only [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, originalRawVVPair_reads_same_U]

#print axioms originalRawVVPair_reads_same_U
#print axioms originalRawVVPair_reads_same_U_pow
#print axioms originalRawVVPair_U_nonvanishing

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
