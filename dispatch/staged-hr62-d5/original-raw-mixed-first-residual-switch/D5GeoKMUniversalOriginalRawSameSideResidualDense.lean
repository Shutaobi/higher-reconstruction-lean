import D5GeoKMRawProjectiveMixedLocalizationSwitch
import D5GeoKMUniversalOriginalRawFrameDenseComparison
import D5GeoKMUniversalOriginalVArbitraryFrameLocalizedRead

/-! Actual same-side residual chart overlaps before inverting the first
coordinate. Both u and v use their own first coefficient read and
their actual four residual ratios. The dense target is the fixed old
common function ring; using it to read the graph does not make the
first ratio a unit in the source chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual RawProjectiveMixedSwitch
open scoped BigOperators
universe u

private theorem wholeRawResidual_prod_unit {A : Type u} [CommRing A] (J : Finset (Fin 4))
    (f : Fin 4 → A) (h : ∀ j ∈ J, IsUnit (f j)) : IsUnit (∏ j ∈ J, f j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    rw [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

variable (K : Type u) [Field K] [CharZero K]

abbrev WholeRawResidualAmbient (J : Finset (Fin 4)) := Local (FirstUProduct K) J

def wholeRawSameSideBaseDense (firstV : Bool) (f : Fin 4 → Bool) :
    FirstOriginalReciprocalRawFour K →+* OldVDenseU K :=
  if firstV then firstOriginalVFrameCommon_read K f else firstOriginalUFrameCommon_read K f

private theorem wholeRawSameSideBaseDense_C (firstV : Bool) (f : Fin 4 → Bool) (a : FirstUProduct K) :
    wholeRawSameSideBaseDense K firstV f (MvPolynomial.C a) =
      (if firstV then firstOriginalVCommon K a else firstOriginalUCommon K a) := by
  cases firstV
  · exact MvPolynomial.eval₂Hom_C _ _ _
  · exact MvPolynomial.eval₂Hom_C _ _ _

private theorem wholeRawSameSideBaseDense_X (firstV : Bool) (f : Fin 4 → Bool) (j : Fin 4) :
    wholeRawSameSideBaseDense K firstV f (MvPolynomial.X j) =
      exactOldVDenseURead K (actualOriginalVFrameVar K f j) := by
  cases firstV
  · exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (firstOriginalCommon_residual_frame K f j)
  · exact MvPolynomial.eval₂Hom_X' _ _ _

private theorem wholeRawSameSideRatio_unit (f : Fin 4 → Bool) (j : Fin 4) :
    IsUnit (exactOldVDenseURead K (actualOriginalVFrameVar K f j)) := by
  let g : Fin 4 → Bool := fun k => !(f k)
  have h : j ∈ originalVFrameDiff f g := by
    apply (originalVFrameDiff_mem f g j).mpr
    cases hj : f j <;> simp [g, hj]
  exact IsUnit.map (exactOldVDenseURead K)
    (isUnit_of_mul_eq_one _ _ (originalVArbitraryFrame_flip K f g j h))

private theorem wholeRawSameSideDen_unit (firstV : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    IsUnit (wholeRawSameSideBaseDense K firstV f (denominator (FirstUProduct K) J)) := by
  rw [denominator, map_prod]
  apply wholeRawResidual_prod_unit
  intro j _
  rw [wholeRawSameSideBaseDense_X]
  exact wholeRawSameSideRatio_unit K f j

def wholeRawSameSideDense (firstV : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    WholeRawResidualAmbient K J →+* OldVDenseU K :=
  IsLocalization.Away.lift (S := WholeRawResidualAmbient K J) (g := wholeRawSameSideBaseDense K firstV f)
    (denominator (FirstUProduct K) J) (wholeRawSameSideDen_unit K firstV f J)

theorem wholeRawSameSideDense_original (firstV : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstOriginalReciprocalRawFour K) :
    wholeRawSameSideDense K firstV f J (openRead (FirstUProduct K) J a) = wholeRawSameSideBaseDense K firstV f a :=
  IsLocalization.Away.lift_eq (S := WholeRawResidualAmbient K J) (g := wholeRawSameSideBaseDense K firstV f)
    (denominator (FirstUProduct K) J) (wholeRawSameSideDen_unit K firstV f J) a

theorem wholeRawSameSideDense_C (firstV : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstUProduct K) :
    wholeRawSameSideDense K firstV f J (openRead (FirstUProduct K) J (MvPolynomial.C a)) =
      (if firstV then firstOriginalVCommon K a else firstOriginalUCommon K a) :=
  (wholeRawSameSideDense_original K firstV f J _).trans (wholeRawSameSideBaseDense_C K firstV f a)

theorem wholeRawSameSideDense_coordinate (firstV : Bool) (f : Fin 4 → Bool)
    (J : Finset (Fin 4)) (j : Fin 4) :
    wholeRawSameSideDense K firstV f J (coordinate (FirstUProduct K) J j) =
      exactOldVDenseURead K (actualOriginalVFrameVar K f j) :=
  (wholeRawSameSideDense_original K firstV f J _).trans (wholeRawSameSideBaseDense_X K firstV f j)

#print axioms wholeRawSameSideDense_original
#print axioms wholeRawSameSideDense_C
#print axioms wholeRawSameSideDense_coordinate

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
