import D5GeoKMOriginalUProductResidualDense
import D5GeoKMOriginalUFirstWireProductClosureIdeal
import D5GeoKMFixedDenseReadLocalizationIdeal

/-! On every actual same-u residual principal overlap the smaller
first-wire graph ideal is literally the image of the raw local ideal.
This uses extension of the same ideals, not flatness of the coefficient
quotient or a new graph closure after specialization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalUProductResidualIdealRawRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalUProductResidualIdealNormRing : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance originalUProductResidualIdealTarget : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

omit [CharZero K] in
private theorem originalUProductResidual_graph_open_square (J : Finset (Fin 4)) :
    (originalUProductResidualAmbientProjection K J).comp (openRead (FirstUProduct K) J) =
      (openRead (OldUChart K) J).comp (originalWholeUNormalizedMap K) := by
  apply RingHom.ext
  exact originalUProductResidualAmbientProjection_mk K J

private theorem originalURawResidual_ker_extension (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    RingHom.ker (wholeRawSameSideDense K false f J) =
      (RingHom.ker (firstOriginalUFrameCommon_read K f)).map (openRead (FirstUProduct K) J) := by
  apply ActualGraphCut.fixed_dense_read_localization_kernel_map
  apply RingHom.ext
  exact wholeRawSameSideDense_original K false f J

private theorem originalUProductResidual_ker_extension (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    RingHom.ker (originalUProductResidualDense K f J) =
      (RingHom.ker (originalWholeUNormalizedGraphRead K f)).map (openRead (OldUChart K) J) := by
  apply ActualGraphCut.fixed_dense_read_localization_kernel_map
  apply RingHom.ext
  exact originalUProductResidualDense_read K f J

theorem originalUProductResidual_graph_kernel_comap (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (RingHom.ker (originalUProductResidualDense K f J)).comap (originalUProductResidualAmbientProjection K J) =
      RingHom.ker (wholeRawSameSideDense K false f J) := by
  rw [RingHom.comap_ker, originalUProductResidual_graph_read_comp]

theorem originalUProductResidual_graph_kernel_map (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (RingHom.ker (wholeRawSameSideDense K false f J)).map (originalUProductResidualAmbientProjection K J) =
      RingHom.ker (originalUProductResidualDense K f J) := by
  rw [originalURawResidual_ker_extension K f J, originalUProductResidual_ker_extension K f J]
  rw [← originalUFirstWireProduct_graph_map K f]
  rw [Ideal.map_map, Ideal.map_map, originalUProductResidual_graph_open_square K J]

#print axioms originalUProductResidual_graph_kernel_comap
#print axioms originalUProductResidual_graph_kernel_map

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
