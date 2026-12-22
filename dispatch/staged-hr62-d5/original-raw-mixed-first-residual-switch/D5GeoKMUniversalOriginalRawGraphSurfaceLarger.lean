import D5GeoKMUniversalOriginalRawGraphSurfaceRead
import D5GeoKMUniversalOriginalRawResidualLargerGraph

/-! Every further actual J' refinement, on the same first side or on
the genuine reciprocal open, lies over the same original Surface. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch HROriginalWireBase
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem originalSameSideGraphSurfaceCoeff_larger (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4))
    (h : J ⊆ J') :
    (wholeRawResidualLargerGraph K s f J J' h).comp (originalSameSideGraphSurfaceCoeff K s f J) =
      originalSameSideGraphSurfaceCoeff K s f J' := by
  let R := FirstUProduct K
  apply RingHom.ext
  intro x
  change wholeRawResidualLargerGraph K s f J J' h
      (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) (openRead R J (MvPolynomial.C x))) =
    ActualGraphCut.cutRead (wholeRawSameSideDense K s f J') (openRead R J' (MvPolynomial.C x))
  rw [wholeRawResidualLargerGraph_mk, residualRefinement_read]

theorem originalSameSideGraphSurfaceRead_larger (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4))
    (h : J ⊆ J') :
    (wholeRawResidualLargerGraph K s f J J' h).comp (originalSameSideGraphSurfaceRead K s f J) =
      originalSameSideGraphSurfaceRead K s f J' :=
  originalRawSurfaceRead_comp_of K _ _ _
    (originalSameSideGraphSurfaceCoeff_F K s f J) (originalSameSideGraphSurfaceCoeff_F K s f J')
    (originalSameSideGraphSurfaceCoeff_larger K s f J J' h)

private theorem originalMixedGraphSurfaceCoeff_larger (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4))
    (h : J ⊆ J') :
    (mixedRawResidualLargerGraph K s f J J' h).comp (originalMixedGraphSurfaceCoeff K s f J) =
      originalMixedGraphSurfaceCoeff K s f J' := by
  let R := FirstRawProjectiveReciprocal K
  apply RingHom.ext
  intro x
  change mixedRawResidualLargerGraph K s f J J' h
      (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J)
        (openRead R J (MvPolynomial.C (firstRawProjectiveRead K x)))) =
    ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J')
      (openRead R J' (MvPolynomial.C (firstRawProjectiveRead K x)))
  rw [mixedRawResidualLargerGraph_mk, residualRefinement_read]

theorem originalMixedGraphSurfaceRead_larger (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4))
    (h : J ⊆ J') :
    (mixedRawResidualLargerGraph K s f J J' h).comp (originalMixedGraphSurfaceRead K s f J) =
      originalMixedGraphSurfaceRead K s f J' :=
  originalRawSurfaceRead_comp_of K _ _ _
    (originalMixedGraphSurfaceCoeff_F K s f J) (originalMixedGraphSurfaceCoeff_F K s f J')
    (originalMixedGraphSurfaceCoeff_larger K s f J J' h)

#print axioms originalSameSideGraphSurfaceRead_larger
#print axioms originalMixedGraphSurfaceRead_larger

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
