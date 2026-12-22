import D5GeoKMUniversalOriginalWholeURawNormalization
import D5GeoKMUniversalOriginalRawSameSideResidualDense
import D5GeoKMRawProjectiveResidualCoefficientMap

/-! The smaller original u first-wire product on the same-side
principal residual opens. Only the chosen residual ratios are
inverted; the source does not invert Pu or the first ratio V. All
reads remain in the fixed original old common function ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalUProductResidualRawRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalUProductResidualNormalRing : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance originalUProductResidualDenseTarget : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

abbrev OriginalUProductResidualAmbient (J : Finset (Fin 4)) :=
  RawProjectiveMixedSwitch.Local (OldUChart K) J

def originalUProductResidualAmbientProjection (J : Finset (Fin 4)) :
    WholeRawResidualAmbient K J →+* OriginalUProductResidualAmbient K J :=
  residualCoefficientMap (FirstUProduct K) (OldUChart K) (firstURawToChart K) J

omit [CharZero K] in
theorem originalUProductResidualAmbientProjection_mk (J : Finset (Fin 4)) (a : FirstOriginalReciprocalRawFour K) :
    originalUProductResidualAmbientProjection K J (openRead (FirstUProduct K) J a) =
      openRead (OldUChart K) J (originalWholeUNormalizedMap K a) :=
  residualCoefficientMap_read (FirstUProduct K) (OldUChart K) (firstURawToChart K) J a

omit [CharZero K] in
private theorem originalUProductResidualProjection_denominator (J : Finset (Fin 4)) :
    originalWholeUNormalizedMap K (RawProjectiveMixedSwitch.denominator (FirstUProduct K) J) =
      RawProjectiveMixedSwitch.denominator (OldUChart K) J := by
  change MvPolynomial.map (firstURawToChart K) (RawProjectiveMixedSwitch.denominator (FirstUProduct K) J) = _
  simp only [RawProjectiveMixedSwitch.denominator, map_prod, MvPolynomial.map_X]

private theorem originalUProductResidualWholeDense_read (f : Fin 4 → Bool) (a : FirstOriginalReciprocalRawFour K) :
    originalWholeUNormalizedGraphRead K f (originalWholeUNormalizedMap K a) =
      wholeRawSameSideBaseDense K false f a :=
  DFunLike.congr_fun (originalWholeUNormalizedGraphRead_comp K f) a

private theorem originalUProductResidual_denominator_unit (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    IsUnit (originalWholeUNormalizedGraphRead K f (RawProjectiveMixedSwitch.denominator (OldUChart K) J)) := by
  let a := RawProjectiveMixedSwitch.denominator (FirstUProduct K) J
  have hu : IsUnit (openRead (FirstUProduct K) J a) :=
    IsLocalization.Away.algebraMap_isUnit (S := WholeRawResidualAmbient K J) a
  have hm := hu.map (wholeRawSameSideDense K false f J)
  rw [wholeRawSameSideDense_original K false f J a] at hm
  rw [← originalUProductResidualProjection_denominator K J, originalUProductResidualWholeDense_read K f]
  exact hm

def originalUProductResidualDense (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    OriginalUProductResidualAmbient K J →+* OldVDenseU K :=
  IsLocalization.Away.lift (S := OriginalUProductResidualAmbient K J) (g := originalWholeUNormalizedGraphRead K f)
    (RawProjectiveMixedSwitch.denominator (OldUChart K) J) (originalUProductResidual_denominator_unit K f J)

theorem originalUProductResidualDense_read (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (b : OriginalWholeUNormalizedAmbient K) :
    originalUProductResidualDense K f J (openRead (OldUChart K) J b) = originalWholeUNormalizedGraphRead K f b :=
  IsLocalization.Away.lift_eq (S := OriginalUProductResidualAmbient K J) (g := originalWholeUNormalizedGraphRead K f)
    (RawProjectiveMixedSwitch.denominator (OldUChart K) J) (originalUProductResidual_denominator_unit K f J) b

theorem originalUProductResidual_graph_read_comp (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (originalUProductResidualDense K f J).comp (originalUProductResidualAmbientProjection K J) =
      wholeRawSameSideDense K false f J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (RawProjectiveMixedSwitch.denominator (FirstUProduct K) J))
  apply RingHom.ext
  intro a
  change originalUProductResidualDense K f J
      (originalUProductResidualAmbientProjection K J (openRead (FirstUProduct K) J a)) =
    wholeRawSameSideDense K false f J (openRead (FirstUProduct K) J a)
  rw [originalUProductResidualAmbientProjection_mk, originalUProductResidualDense_read, wholeRawSameSideDense_original]
  exact originalUProductResidualWholeDense_read K f a

#print axioms originalUProductResidualAmbientProjection_mk
#print axioms originalUProductResidualDense_read
#print axioms originalUProductResidual_graph_read_comp

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
