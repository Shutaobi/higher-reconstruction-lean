import D5GeoKMUniversalOriginalRawMixedFrameSwitch
import D5GeoKMUniversalOriginalRawReciprocalFourFrameKernel
import D5GeoKMUniversalOriginalVArbitraryFrameLocalizedRead

/-! Localize the two actual before-wire raw reciprocal dense reads on
the same mixed chart. Each original residual ratio is a unit in the
same old common target, because the complementary normalized ratio is
its literal inverse. In particular these are extensions of the
accepted original raw evaluations, not freshly chosen dense arrows. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual RawProjectiveMixedSwitch
open scoped BigOperators
universe u

private theorem originalRawMixed_product_unit {R : Type u} [CommRing R] (J : Finset (Fin 4))
    (f : Fin 4 → R) (h : ∀ j ∈ J, IsUnit (f j)) : IsUnit (∏ j ∈ J, f j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    rw [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

variable (K : Type u) [Field K] [CharZero K]

local instance actualMixedReciprocalAmbientRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)

private theorem originalRawMixed_frameVar_unit (frame : Fin 4 → Bool) (j : Fin 4) :
    IsUnit (exactOldVDenseURead K (actualOriginalVFrameVar K frame j)) := by
  let g : Fin 4 → Bool := fun k => !(frame k)
  have h : j ∈ originalVFrameDiff frame g := by
    apply (originalVFrameDiff_mem frame g j).mpr
    cases hj : frame j <;> simp [g, hj]
  exact IsUnit.map (exactOldVDenseURead K)
    (isUnit_of_mul_eq_one _ _ (originalVArbitraryFrame_flip K frame g j h))

private theorem originalRawMixedV_den_unit (frame : Fin 4 → Bool) (J : Finset (Fin 4)) :
    IsUnit (originalRawReciprocalVFrameDense K frame (denominator (FirstRawProjectiveReciprocal K) J)) := by
  rw [denominator, map_prod]
  apply originalRawMixed_product_unit
  intro j _
  have h : originalRawReciprocalVFrameDense K frame (MvPolynomial.X j) =
      exactOldVDenseURead K (actualOriginalVFrameVar K frame j) := MvPolynomial.eval₂Hom_X' _ _ _
  rw [h]
  exact originalRawMixed_frameVar_unit K frame j

private theorem originalRawMixedU_den_unit (frame : Fin 4 → Bool) (J : Finset (Fin 4)) :
    IsUnit (originalRawReciprocalUFrameDense K frame (denominator (FirstRawProjectiveReciprocal K) J)) := by
  rw [denominator, map_prod]
  apply originalRawMixed_product_unit
  intro j _
  have h : originalRawReciprocalUFrameDense K frame (MvPolynomial.X j) =
      exactSixthVToOldVDenseU K (sixthActualAlternateDenseVar K (actualSixthRelativeFrameFlip frame) j) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [h, firstOriginalCommon_residual_frame]
  exact originalRawMixed_frameVar_unit K frame j

def actualRawMixedVFrameDense (frame : Fin 4 → Bool) (J : Finset (Fin 4)) :
    ActualRawMixedFrameAmbient K J →+* OldVDenseU K :=
  IsLocalization.Away.lift (S := ActualRawMixedFrameAmbient K J) (g := originalRawReciprocalVFrameDense K frame)
    (denominator (FirstRawProjectiveReciprocal K) J) (originalRawMixedV_den_unit K frame J)

theorem actualRawMixedVFrameDense_original (frame : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstRawReciprocalFourAmbient K) :
    actualRawMixedVFrameDense K frame J (openRead (FirstRawProjectiveReciprocal K) J a) =
      originalRawReciprocalVFrameDense K frame a :=
  IsLocalization.Away.lift_eq (S := ActualRawMixedFrameAmbient K J) (g := originalRawReciprocalVFrameDense K frame)
    (denominator (FirstRawProjectiveReciprocal K) J) (originalRawMixedV_den_unit K frame J) a

def actualRawMixedUFrameDense (frame : Fin 4 → Bool) (J : Finset (Fin 4)) :
    ActualRawMixedFrameAmbient K J →+* OldVDenseU K :=
  IsLocalization.Away.lift (S := ActualRawMixedFrameAmbient K J) (g := originalRawReciprocalUFrameDense K frame)
    (denominator (FirstRawProjectiveReciprocal K) J) (originalRawMixedU_den_unit K frame J)

theorem actualRawMixedUFrameDense_original (frame : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstRawReciprocalFourAmbient K) :
    actualRawMixedUFrameDense K frame J (openRead (FirstRawProjectiveReciprocal K) J a) =
      originalRawReciprocalUFrameDense K frame a :=
  IsLocalization.Away.lift_eq (S := ActualRawMixedFrameAmbient K J) (g := originalRawReciprocalUFrameDense K frame)
    (denominator (FirstRawProjectiveReciprocal K) J) (originalRawMixedU_den_unit K frame J) a

theorem actualRawMixedVFrameDense_C (frame : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstRawProjectiveReciprocal K) :
    actualRawMixedVFrameDense K frame J (openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.C a)) =
      originalRawVFirstReciprocalRead K a :=
  (actualRawMixedVFrameDense_original K frame J _).trans (MvPolynomial.eval₂Hom_C _ _ _)

theorem actualRawMixedVFrameDense_coordinate (frame : Fin 4 → Bool) (J : Finset (Fin 4)) (j : Fin 4) :
    actualRawMixedVFrameDense K frame J (coordinate (FirstRawProjectiveReciprocal K) J j) =
      exactOldVDenseURead K (actualOriginalVFrameVar K frame j) :=
  (actualRawMixedVFrameDense_original K frame J _).trans (MvPolynomial.eval₂Hom_X' _ _ _)

#print axioms actualRawMixedVFrameDense_original
#print axioms actualRawMixedUFrameDense_original
#print axioms actualRawMixedVFrameDense_C
#print axioms actualRawMixedVFrameDense_coordinate

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
