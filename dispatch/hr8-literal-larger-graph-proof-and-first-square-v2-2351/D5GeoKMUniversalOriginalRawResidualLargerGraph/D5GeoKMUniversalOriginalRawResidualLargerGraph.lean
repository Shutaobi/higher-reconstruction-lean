import D5GeoKMUniversalOriginalRawResidualLargerDense

/-! The actual raw graph closure on larger J' is the literal
complement-product principal open in the same graph on J, in both
first-ratio orientations and before that ratio is inverted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
private theorem rawLargerGraph_factor {R : Type u} [CommRing R] (J J' : Finset (Fin 4)) (h : J ⊆ J')
    (F : Local R J →+* OldVDenseU K) (G : Local R J' →+* OldVDenseU K)
    (hG : G.comp (residualRefinement R J J' h) = F) :
    (G.comp (residualRefinementAwayEquiv R J J' h).toRingHom).comp
      (algebraMap (Local R J) (ResidualRefinementAway R J J')) = F := by
  change G.comp ((residualRefinementAwayEquiv R J J' h).toRingHom.comp
      (algebraMap (Local R J) (ResidualRefinementAway R J J'))) = F
  rw [residualRefinementAwayEquiv_comp, hG]

def wholeRawResidualLargerGraphEquiv (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    ActualGraphCut.CutAway (wholeRawSameSideDense K s f J) (residualRefinementAdditional (FirstUProduct K) J J') ≃+*
      WholeRawSameSideCut K s f J' :=
  ActualGraphCut.representedPrincipalCut
    (A := WholeRawResidualAmbient K J) (B := WholeRawResidualAmbient K J') (T := OldVDenseU K)
    (wholeRawSameSideDense K s f J) (residualRefinementAdditional (FirstUProduct K) J J')
    (wholeRawSameSideDense K s f J') (residualRefinementAwayEquiv (FirstUProduct K) J J' h)
    (rawLargerGraph_factor K J J' h _ _ (wholeRawResidualLarger_same_dense K s f J J' h))

def mixedRawResidualLargerGraphEquiv (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    ActualGraphCut.CutAway (actualRawProjectiveFrameDense K ⟨s, f⟩ J)
      (residualRefinementAdditional (FirstRawProjectiveReciprocal K) J J') ≃+*
    ActualRawProjectiveFrameCut K ⟨s, f⟩ J' :=
  ActualGraphCut.representedPrincipalCut
    (A := ActualRawMixedFrameAmbient K J) (B := ActualRawMixedFrameAmbient K J') (T := OldVDenseU K)
    (actualRawProjectiveFrameDense K ⟨s, f⟩ J) (residualRefinementAdditional (FirstRawProjectiveReciprocal K) J J')
    (actualRawProjectiveFrameDense K ⟨s, f⟩ J') (residualRefinementAwayEquiv (FirstRawProjectiveReciprocal K) J J' h)
    (rawLargerGraph_factor K J J' h _ _ (mixedRawResidualLarger_same_dense K s f J J' h))

def wholeRawResidualLargerGraph (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    WholeRawSameSideCut K s f J →+* WholeRawSameSideCut K s f J' :=
  (wholeRawResidualLargerGraphEquiv K s f J J' h).toRingHom.comp
    (algebraMap (WholeRawSameSideCut K s f J)
      (ActualGraphCut.CutAway (wholeRawSameSideDense K s f J) (residualRefinementAdditional (FirstUProduct K) J J')))

def mixedRawResidualLargerGraph (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    ActualRawProjectiveFrameCut K ⟨s, f⟩ J →+* ActualRawProjectiveFrameCut K ⟨s, f⟩ J' :=
  (mixedRawResidualLargerGraphEquiv K s f J J' h).toRingHom.comp
    (algebraMap (ActualRawProjectiveFrameCut K ⟨s, f⟩ J)
      (ActualGraphCut.CutAway (actualRawProjectiveFrameDense K ⟨s, f⟩ J)
        (residualRefinementAdditional (FirstRawProjectiveReciprocal K) J J')))

theorem wholeRawResidualLargerGraph_mk (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4)) (h : J ⊆ J')
    (x : WholeRawResidualAmbient K J) :
    wholeRawResidualLargerGraph K s f J J' h (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) x) =
      ActualGraphCut.cutRead (wholeRawSameSideDense K s f J') (residualRefinement (FirstUProduct K) J J' h x) := by
  let R := FirstUProduct K
  let G := wholeRawSameSideDense K s f J'
  have hx := ActualGraphCut.representedPrincipalCut_read
    (A := WholeRawResidualAmbient K J) (B := WholeRawResidualAmbient K J') (T := OldVDenseU K)
    (wholeRawSameSideDense K s f J) (residualRefinementAdditional R J J') G
    (residualRefinementAwayEquiv R J J' h) (rawLargerGraph_factor K J J' h _ _ (wholeRawResidualLarger_same_dense K s f J J' h)) x
  exact hx.trans (congrArg (ActualGraphCut.cutRead G) (DFunLike.congr_fun (residualRefinementAwayEquiv_comp R J J' h) x))

theorem mixedRawResidualLargerGraph_mk (s : Bool) (f : Fin 4 → Bool) (J J' : Finset (Fin 4)) (h : J ⊆ J')
    (x : ActualRawMixedFrameAmbient K J) :
    mixedRawResidualLargerGraph K s f J J' h (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J) x) =
      ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J')
        (residualRefinement (FirstRawProjectiveReciprocal K) J J' h x) := by
  let R := FirstRawProjectiveReciprocal K
  let G := actualRawProjectiveFrameDense K ⟨s, f⟩ J'
  have hx := ActualGraphCut.representedPrincipalCut_read
    (A := ActualRawMixedFrameAmbient K J) (B := ActualRawMixedFrameAmbient K J') (T := OldVDenseU K)
    (actualRawProjectiveFrameDense K ⟨s, f⟩ J) (residualRefinementAdditional R J J') G
    (residualRefinementAwayEquiv R J J' h) (rawLargerGraph_factor K J J' h _ _ (mixedRawResidualLarger_same_dense K s f J J' h)) x
  exact hx.trans (congrArg (ActualGraphCut.cutRead G) (DFunLike.congr_fun (residualRefinementAwayEquiv_comp R J J' h) x))

#print axioms wholeRawResidualLargerGraph_mk
#print axioms mixedRawResidualLargerGraph_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
