import D5GeoKMUniversalOriginalRawSameSideResidualDense
import D5GeoKMLocalizedActualGraphCut

/-! The actual residual overlap before the first ratio is inverted
is the literal principal open in that same original graph K[u/v,...]
quotient. Against the pinned reductions, both carrier parameters and
the Ore-localization input are explicit. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance wholeRawSameSidePrincipalBaseRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

private abbrev wholeRawSameSidePrincipalDen (J : Finset (Fin 4)) : FirstOriginalReciprocalRawFour K :=
  denominator (FirstUProduct K) J

private def wholeRawSameSidePrincipalRead (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    Localization.Away (wholeRawSameSidePrincipalDen K J) →+* OldVDenseU K :=
  wholeRawSameSideDense K s f J

private theorem wholeRawSameSidePrincipalRead_factor (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (wholeRawSameSidePrincipalRead K s f J).comp
      (algebraMap (FirstOriginalReciprocalRawFour K) (Localization.Away (wholeRawSameSidePrincipalDen K J))) =
      wholeRawSameSideBaseDense K s f :=
  RingHom.ext (wholeRawSameSideDense_original K s f J)

def wholeRawSameSideCutPrincipalEquiv (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    ActualGraphCut.Cut (wholeRawSameSidePrincipalRead K s f J) ≃+*
      ActualGraphCut.CutAway (wholeRawSameSideBaseDense K s f) (wholeRawSameSidePrincipalDen K J) :=
  ActualGraphCut.localAffineCutEquiv
    (A := FirstOriginalReciprocalRawFour K) (S := OldVDenseU K)
    (wholeRawSameSideBaseDense K s f) (wholeRawSameSidePrincipalDen K J)
    (wholeRawSameSidePrincipalRead K s f J) (wholeRawSameSidePrincipalRead_factor K s f J)

theorem wholeRawSameSideCutPrincipalEquiv_mk (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstOriginalReciprocalRawFour K) :
    wholeRawSameSideCutPrincipalEquiv K s f J
      (ActualGraphCut.cutRead (wholeRawSameSidePrincipalRead K s f J) (openRead (FirstUProduct K) J a)) =
      algebraMap (ActualGraphCut.Cut (wholeRawSameSideBaseDense K s f))
        (ActualGraphCut.CutAway (wholeRawSameSideBaseDense K s f) (wholeRawSameSidePrincipalDen K J))
        (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) a) :=
  ActualGraphCut.localAffineCutEquiv_original
    (A := FirstOriginalReciprocalRawFour K) (S := OldVDenseU K)
    (wholeRawSameSideBaseDense K s f) (wholeRawSameSidePrincipalDen K J)
    (wholeRawSameSidePrincipalRead K s f J) (wholeRawSameSidePrincipalRead_factor K s f J) a

#print axioms wholeRawSameSideCutPrincipalEquiv_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
