import D5GeoKMRawProjectiveResidualRefinement
import D5GeoKMUniversalOriginalRawMixedFrameParityCocycle

/-! Enlarging the set of inverted residual slots commutes with the
literal first reciprocal and residual switches on the same chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch

universe u
variable (R : Type u) [CommRing R]

private theorem residualRefinement_coefficientChange (α : R →+* R) (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    (residualRefinement R J J' h).comp (coefficientChange R α J) =
      (coefficientChange R α J').comp (residualRefinement R J J' h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro x
    change residualRefinement R J J' h (coefficientChange R α J (openRead R J (MvPolynomial.C x))) =
      coefficientChange R α J' (residualRefinement R J J' h (openRead R J (MvPolynomial.C x)))
    simp only [coefficientChange_C, residualRefinement_read]
  · intro j
    change residualRefinement R J J' h (coefficientChange R α J (coordinate R J j)) =
      coefficientChange R α J' (residualRefinement R J J' h (coordinate R J j))
    simp only [coefficientChange_coordinate, residualRefinement_coordinate]

private theorem residualRefinement_toggle (α : R →+* R) (J J' : Finset (Fin 4)) (h : J ⊆ J') (flip : Bool) :
    (residualRefinement R J J' h).comp (coefficientToggle R α J flip) =
      (coefficientToggle R α J' flip).comp (residualRefinement R J J' h) := by
  cases flip
  · simp only [coefficientToggle, Bool.false_eq_true, if_false, RingHom.comp_id, RingHom.id_comp]
  · exact residualRefinement_coefficientChange R α J J' h

theorem residualRefinement_mixedToggle (α : R →+* R) (J J' L : Finset (Fin 4)) (h : J ⊆ J') (hL : L ⊆ J)
    (flip : Bool) :
    (residualRefinement R J J' h).comp (mixedRawToggle R α J L flip) =
      (mixedRawToggle R α J' L flip).comp (residualRefinement R J J' h) := by
  let F := residualRefinement R J J' h
  let C := coefficientToggle R α J flip
  let C' := coefficientToggle R α J' flip
  let G := partialSwitch R J L
  let G' := partialSwitch R J' L
  apply RingHom.ext
  intro x
  have h₁ : F (C (G x)) = C' (F (G x)) := DFunLike.congr_fun (residualRefinement_toggle R α J J' h flip) (G x)
  have h₂ : F (G x) = G' (F x) := DFunLike.congr_fun (residualRefinement_switch R J J' L h hL) x
  exact h₁.trans (congrArg C' h₂)

#print axioms residualRefinement_mixedToggle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch
