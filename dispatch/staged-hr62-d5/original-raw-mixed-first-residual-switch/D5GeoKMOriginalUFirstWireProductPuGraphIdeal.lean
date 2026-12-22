import D5GeoKMOriginalUFirstWireProductPuOpen
import D5GeoKMOriginalUFirstWireProductClosureIdeal
import D5GeoKMOriginalPuFirstWireProductClosureIdeal
import D5GeoKMOriginalRawPuGraphIdealRestriction

/-! Extend the already computed original U *graph* ideal by Pu and
transport it to the smaller named Pu ambient. It equals the actual
alternate graph dense kernel there. The argument uses the true raw
localized ideal and a literal projection square, not base-change
invariance of schematic closure. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalUProductPuIdealRawRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalUProductPuIdealNormRing : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance originalUProductPuIdealCoeffRing : CommRing (MvPolynomial (Fin 4) (OldUPrincipal K)) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUPrincipal K)

omit [CharZero K] in
private theorem originalURawPuProductPresentation_comp :
    (firstURawWholePuPresentation K).toRingHom.comp (firstURawWholeAmbientPuRead K) = firstURawWholePuMap K := by
  apply RingHom.ext
  exact firstURawWholePuPresentation_reads K

private theorem originalURawPuGraphIdeal_pushforward (f : Fin 4 → Bool) :
    (RingHom.ker (firstOriginalUFrameCommon_read K f)).map (firstURawWholePuMap K) =
      RingHom.ker (firstURawOnPuDenseRead K (actualSixthRelativeFrameFlip f)) := by
  rw [originalRawPuNormalized_kernel_extension K f, Ideal.map_map, originalURawPuProductPresentation_comp K]

theorem originalUFirstWireProductPu_graph_ideal_map (f : Fin 4 → Bool) :
    (RingHom.ker (originalWholeUNormalizedGraphRead K f)).map (originalUFirstWireProductPuMap K) =
      RingHom.ker (sixthActualAlternateDenseRead K (actualSixthRelativeFrameFlip f)) := by
  rw [← originalUFirstWireProduct_graph_map K f, Ideal.map_map, ← originalUFirstWireProductPu_projection_square K,
    ← Ideal.map_map, originalURawPuGraphIdeal_pushforward K f, originalPuFirstWireProduct_graph_map]

theorem originalUFirstWireProductPu_graph_ideal_localization (f : Fin 4 → Bool) :
    ((RingHom.ker (originalWholeUNormalizedGraphRead K f)).map (originalUFirstWireProductPuOpenRead K)).map
        (originalUFirstWireProductPuEquiv K).toRingHom =
      RingHom.ker (sixthActualAlternateDenseRead K (actualSixthRelativeFrameFlip f)) := by
  have he : (originalUFirstWireProductPuEquiv K).toRingHom.comp (originalUFirstWireProductPuOpenRead K) =
      originalUFirstWireProductPuMap K := by
    apply RingHom.ext
    exact originalUFirstWireProductPuEquiv_read K
  rw [Ideal.map_map, he, originalUFirstWireProductPu_graph_ideal_map]

#print axioms originalUFirstWireProductPu_graph_ideal_map
#print axioms originalUFirstWireProductPu_graph_ideal_localization

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
