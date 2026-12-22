import D5GeoKMFixedDenseReadLocalizationIdeal
import D5GeoKMUniversalOriginalWholeRawVResidualNormalize
import D5GeoKMRawProjectiveResidualCoefficientMap

/-! The exact graph ideal in the smaller original v first-wire
product, on any actual residual principal overlap. The smaller
product's quotient map and the original raw quotient map form an
honest ring square through the already checked normalization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual OriginalRatioAmbient RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalVProductResidualWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalVProductResidualDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

def originalVProductResidualAmbientProjection (J : Finset (Fin 4)) :
    WholeRawResidualAmbient K J →+* AmbientOverlap K J :=
  residualCoefficientMap (FirstUProduct K) (OldVChart K) (firstVRawToOldV K) J

theorem originalVProductResidualAmbientProjection_mk (J : Finset (Fin 4)) (a : FirstOriginalReciprocalRawFour K) :
    originalVProductResidualAmbientProjection K J (openRead (FirstUProduct K) J a) =
      ambientOpen K J (firstVWholeRawFrameNormalizedMap K a) :=
  residualCoefficientMap_read (FirstUProduct K) (OldVChart K) (firstVRawToOldV K) J a

theorem originalVProductResidual_graph_quotient_square (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (originalWholeRawVResidualNormalize K f J).toRingHom.comp (ActualGraphCut.cutRead (wholeRawSameSideDense K true f J)) =
      (originalVActualFrameLocalizedCutMk K f J).comp (originalVProductResidualAmbientProjection K J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (RawProjectiveMixedSwitch.denominator (FirstUProduct K) J))
  apply RingHom.ext
  intro a
  change originalWholeRawVResidualNormalize K f J
    (ActualGraphCut.cutRead (wholeRawSameSideDense K true f J) (openRead (FirstUProduct K) J a)) =
    originalVActualFrameLocalizedCutMk K f J (originalVProductResidualAmbientProjection K J (openRead (FirstUProduct K) J a))
  rw [originalVProductResidualAmbientProjection_mk]
  exact originalWholeRawVResidualNormalize_read K f J a

theorem originalVProductResidual_graph_kernel_comap (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (RingHom.ker (originalVActualFrameLocalizedRead K f J)).comap (originalVProductResidualAmbientProjection K J) =
      RingHom.ker (wholeRawSameSideDense K true f J) := by
  have hq : RingHom.ker (originalVActualFrameLocalizedCutMk K f J) =
      RingHom.ker (originalVActualFrameLocalizedRead K f J) := by
    change RingHom.ker (Ideal.Quotient.mk (RingHom.ker (originalVActualFrameLocalizedRead K f J))) = _
    rw [Ideal.mk_ker]
  rw [← hq, RingHom.comap_ker, ← originalVProductResidual_graph_quotient_square K f J,
    RingHom.ker_comp_of_injective _ (originalWholeRawVResidualNormalize K f J).injective]
  change RingHom.ker (Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideDense K true f J))) = _
  rw [Ideal.mk_ker]

theorem originalVProductResidual_graph_ideal_extension (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (RingHom.ker (originalVActualFrameLocalizedRead K f J)).comap (originalVProductResidualAmbientProjection K J) =
      (RingHom.ker (firstOriginalVFrameCommon_read K f)).map (openRead (FirstUProduct K) J) := by
  rw [originalVProductResidual_graph_kernel_comap]
  apply ActualGraphCut.fixed_dense_read_localization_kernel_map
  apply RingHom.ext
  intro a
  exact wholeRawSameSideDense_original K true f J a

#print axioms originalVProductResidual_graph_quotient_square
#print axioms originalVProductResidual_graph_kernel_comap
#print axioms originalVProductResidual_graph_ideal_extension

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
