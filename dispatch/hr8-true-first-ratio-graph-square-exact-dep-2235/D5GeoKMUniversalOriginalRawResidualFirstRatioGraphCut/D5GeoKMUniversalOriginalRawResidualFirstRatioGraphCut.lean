import D5GeoKMRepresentedActualPrincipalGraphCut
import D5GeoKMUniversalOriginalRawResidualToFirstRatio
import D5GeoKMUniversalOriginalRawSameSideResidualCut
import D5GeoKMUniversalOriginalRawMixedFrameActualQuotCocycle

/-! Literal first-ratio restriction on the original graph itself.
After taking a same-side residual cut, the mixed graph cut is its
principal open at the first ratio. The fixed dense target remains
OldVDenseU, so this is not a new closure following a base change. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem wholeRawResidualFirstRatio_cut_factors (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    ((actualRawProjectiveFrameDense K ⟨s, f⟩ J).comp (wholeRawResidualFirstRatioOpenEquiv K J).toRingHom).comp
      (algebraMap (WholeRawResidualAmbient K J) (WholeRawResidualFirstRatioOpen K J)) =
      wholeRawSameSideDense K s f J := by
  change (actualRawProjectiveFrameDense K ⟨s, f⟩ J).comp (actualRawResidualToFirstRatio K J) =
    wholeRawSameSideDense K s f J
  exact actualRawResidualToFirstRatio_same_dense K s f J

def wholeRawSameSideCutFirstRatioEquiv (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    ActualGraphCut.CutAway (wholeRawSameSideDense K s f J) (wholeRawResidualFirstRatioDen K J) ≃+*
      ActualRawProjectiveFrameCut K ⟨s, f⟩ J :=
  ActualGraphCut.representedPrincipalCut
    (A := WholeRawResidualAmbient K J) (B := ActualRawMixedFrameAmbient K J) (T := OldVDenseU K)
    (wholeRawSameSideDense K s f J) (wholeRawResidualFirstRatioDen K J) (actualRawProjectiveFrameDense K ⟨s, f⟩ J)
    (wholeRawResidualFirstRatioOpenEquiv K J) (wholeRawResidualFirstRatio_cut_factors K s f J)

def wholeRawSameSideCutFirstRatioRestriction (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    WholeRawSameSideCut K s f J →+* ActualRawProjectiveFrameCut K ⟨s, f⟩ J :=
  (wholeRawSameSideCutFirstRatioEquiv K s f J).toRingHom.comp
    (algebraMap (WholeRawSameSideCut K s f J)
      (ActualGraphCut.CutAway (wholeRawSameSideDense K s f J) (wholeRawResidualFirstRatioDen K J)))

theorem wholeRawSameSideCutFirstRatioRestriction_mk (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (x : WholeRawResidualAmbient K J) :
    wholeRawSameSideCutFirstRatioRestriction K s f J
      (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) x) =
      ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J) (actualRawResidualToFirstRatio K J x) :=
  ActualGraphCut.representedPrincipalCut_read
    (A := WholeRawResidualAmbient K J) (B := ActualRawMixedFrameAmbient K J) (T := OldVDenseU K)
    (wholeRawSameSideDense K s f J) (wholeRawResidualFirstRatioDen K J) (actualRawProjectiveFrameDense K ⟨s, f⟩ J)
    (wholeRawResidualFirstRatioOpenEquiv K J) (wholeRawResidualFirstRatio_cut_factors K s f J) x

#print axioms wholeRawSameSideCutFirstRatioEquiv
#print axioms wholeRawSameSideCutFirstRatioRestriction_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
