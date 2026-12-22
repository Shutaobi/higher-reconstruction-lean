import D5GeoKMUniversalOriginalRawGraphSurfaceRead

/-! All genuine graph transitions lie over the one original lower
contraction Surface. The switch in the first ratio fixes all lower
marked coordinates (Xhat,Yhat,Zhat,b_i), not the extra U/V coordinate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch HROriginalWireBase
universe u
variable (K : Type u) [Field K]

private theorem originalMixedRaw_old_coordinate_fixed (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (x : FirstUProduct K)
    (hx : firstRawProjectiveFlip K (firstRawProjectiveRead K x) = firstRawProjectiveRead K x) :
    actualRawProjectiveFrameTransition K ⟨s, f⟩ ⟨t, g⟩ J
      (openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C (firstRawProjectiveRead K x))) =
      openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C (firstRawProjectiveRead K x)) := by
  let R := FirstRawProjectiveReciprocal K
  let α := firstRawProjectiveFlip K
  let L := originalVFrameDiff f g
  change coefficientToggle R α J (decide (s ≠ t))
      (partialSwitch R J L (openRead R J (MvPolynomial.C (firstRawProjectiveRead K x)))) =
        openRead R J (MvPolynomial.C (firstRawProjectiveRead K x))
  rw [partialSwitch_C]
  by_cases h : s ≠ t
  · have ht : decide (s ≠ t) = true := by simp [h]
    rw [ht]
    change coefficientChange R α J (openRead R J (MvPolynomial.C (firstRawProjectiveRead K x))) =
      openRead R J (MvPolynomial.C (firstRawProjectiveRead K x))
    rw [coefficientChange_C]
    exact congrArg (fun y : R => openRead R J (MvPolynomial.C y)) hx
  · simp [coefficientToggle, h]

variable [CharZero K]

private theorem originalMixedGraph_cut_old_coordinate_fixed (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) (x : FirstUProduct K)
    (hx : firstRawProjectiveFlip K (firstRawProjectiveRead K x) = firstRawProjectiveRead K x) :
    (actualRawProjectiveFrameCutTransition K ⟨s, f⟩ ⟨t, g⟩ J h).comp (originalMixedGraphSurfaceCoeff K s f J) x =
      originalMixedGraphSurfaceCoeff K t g J x := by
  let R := FirstRawProjectiveReciprocal K
  change actualRawProjectiveFrameCutTransition K ⟨s, f⟩ ⟨t, g⟩ J h
      (ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨s, f⟩ J)
        (openRead R J (MvPolynomial.C (firstRawProjectiveRead K x)))) =
    ActualGraphCut.cutRead (actualRawProjectiveFrameDense K ⟨t, g⟩ J)
      (openRead R J (MvPolynomial.C (firstRawProjectiveRead K x)))
  rw [actualRawProjectiveFrameCutTransition_mk, originalMixedRaw_old_coordinate_fixed K s t f g J x hx]

theorem originalMixedGraphSurfaceRead_transition (s t : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    (actualRawProjectiveFrameCutTransition K ⟨s, f⟩ ⟨t, g⟩ J h).comp (originalMixedGraphSurfaceRead K s f J) =
      originalMixedGraphSurfaceRead K t g J := by
  let e := actualRawProjectiveFrameCutTransition K ⟨s, f⟩ ⟨t, g⟩ J h
  let a := originalMixedGraphSurfaceCoeff K s f J
  let b := originalMixedGraphSurfaceCoeff K t g J
  have ha : a (firstUProdF K) = 0 := originalMixedGraphSurfaceCoeff_F K s f J
  have hb : b (firstUProdF K) = 0 := originalMixedGraphSurfaceCoeff_F K t g J
  have he : e.comp a (firstUProdF K) = 0 := by rw [RingHom.comp_apply, ha, map_zero]
  change e.comp (readSurface K a ha) = readSurface K b hb
  calc
    _ = readSurface K (e.comp a) he := originalRawSurfaceRead_comp_of K a (e.comp a) e ha he rfl
    _ = _ := readSurface_eq_of_original_coordinates K (e.comp a) b he hb
      (fun x => originalMixedGraph_cut_old_coordinate_fixed K s t f g J h _ (firstRawProjectiveFlip_scalar K x))
      (originalMixedGraph_cut_old_coordinate_fixed K s t f g J h _ (firstRawProjectiveFlip_XY K false))
      (originalMixedGraph_cut_old_coordinate_fixed K s t f g J h _ (firstRawProjectiveFlip_XY K true))
      (originalMixedGraph_cut_old_coordinate_fixed K s t f g J h _ (firstRawProjectiveFlip_Z K))
      (fun j => originalMixedGraph_cut_old_coordinate_fixed K s t f g J h _ (firstRawProjectiveFlip_root K j))

private theorem originalSameSideGraphSurfaceCoeff_transition (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    (wholeRawSameSideCutTransition K s f g J h).toRingHom.comp (originalSameSideGraphSurfaceCoeff K s f J) =
      originalSameSideGraphSurfaceCoeff K s g J := by
  let R := FirstUProduct K
  apply RingHom.ext
  intro x
  change wholeRawSameSideCutTransition K s f g J h
      (ActualGraphCut.cutRead (wholeRawSameSideDense K s f J) (openRead R J (MvPolynomial.C x))) =
    ActualGraphCut.cutRead (wholeRawSameSideDense K s g J) (openRead R J (MvPolynomial.C x))
  rw [wholeRawSameSideCutTransition_mk, partialSwitch_C]

theorem originalSameSideGraphSurfaceRead_transition (s : Bool) (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (h : originalVFrameDiff f g ⊆ J) :
    (wholeRawSameSideCutTransition K s f g J h).toRingHom.comp (originalSameSideGraphSurfaceRead K s f J) =
      originalSameSideGraphSurfaceRead K s g J :=
  originalRawSurfaceRead_comp_of K _ _ _ (originalSameSideGraphSurfaceCoeff_F K s f J)
    (originalSameSideGraphSurfaceCoeff_F K s g J) (originalSameSideGraphSurfaceCoeff_transition K s f g J h)

#print axioms originalMixedGraphSurfaceRead_transition
#print axioms originalSameSideGraphSurfaceRead_transition

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
