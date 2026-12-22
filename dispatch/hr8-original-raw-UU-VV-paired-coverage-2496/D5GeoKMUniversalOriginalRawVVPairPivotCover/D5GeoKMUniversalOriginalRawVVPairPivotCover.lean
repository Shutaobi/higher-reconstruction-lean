import D5GeoKMUniversalOriginalWholeRawVPivotCover
import HROriginalKMRawGraphPrincipalOpens
import D5GeoKMUniversalOriginalRawSameSideResidualCut

/-! Both actual v frame legs of a common original overlap are covered
simultaneously by the old named principal pivots. A chosen pair uses
the product in the very same shared original quotient. This works on
all primes after any further ring map, without inverting the first ratio. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual RawProjectiveMixedSwitch HROriginalKMRawGraphPrincipalOpens
universe u v
variable (K : Type u) [Field K] [CharZero K]

local instance rawVVPairCoverAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

local instance rawVVPairCoverCutRing (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    CommRing (WholeRawSameSideCut K true f J) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideDense K true f J))

def originalRawVVPairRightRead (f g : Fin 4 → Bool) (J : Finset (Fin 4)) (h : originalVFrameDiff f g ⊆ J) :
    originalRawFrameRing K true g →+* WholeRawSameSideCut K true f J :=
  (wholeRawSameSideCutTransition K true f g J h).symm.toRingHom.comp (rawSameSideFstRing K true g J)

def originalRawVVPairPivotDen (f g : Fin 4 → Bool) (J : Finset (Fin 4)) (h : originalVFrameDiff f g ⊆ J)
    (i j : Fin 5) : WholeRawSameSideCut K true f J :=
  rawSameSideFstRing K true f J (originalWholeRawVPivotDen K f i) *
    originalRawVVPairRightRead K f g J h (originalWholeRawVPivotDen K g j)

theorem originalRawVVPairPivotPrimeCover {A : Type v} [CommRing A] (f g : Fin 4 → Bool)
    (J : Finset (Fin 4)) (h : originalVFrameDiff f g ⊆ J) (e : WholeRawSameSideCut K true f J →+* A)
    (p : PrimeSpectrum A) :
    ∃ i j : Fin 5, p ∈ PrimeSpectrum.basicOpen (e (originalRawVVPairPivotDen K f g J h i j)) := by
  let left := rawSameSideFstRing K true f J
  let right := originalRawVVPairRightRead K f g J h
  obtain ⟨i, hi⟩ := originalWholeRawVPivotPrimeCover K f (e.comp left) p
  obtain ⟨j, hj⟩ := originalWholeRawVPivotPrimeCover K g (e.comp right) p
  have hi' : e (left (originalWholeRawVPivotDen K f i)) ∉ p.asIdeal := (PrimeSpectrum.mem_basicOpen _ _).mp hi
  have hj' : e (right (originalWholeRawVPivotDen K g j)) ∉ p.asIdeal := (PrimeSpectrum.mem_basicOpen _ _).mp hj
  refine ⟨i, j, (PrimeSpectrum.mem_basicOpen _ _).mpr ?_⟩
  intro hp
  change e (left (originalWholeRawVPivotDen K f i) * right (originalWholeRawVPivotDen K g j)) ∈ p.asIdeal at hp
  rw [map_mul] at hp
  exact (p.isPrime.mem_or_mem hp).elim hi' hj'

#print axioms originalRawVVPairRightRead
#print axioms originalRawVVPairPivotDen
#print axioms originalRawVVPairPivotPrimeCover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
