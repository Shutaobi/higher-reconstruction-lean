import HROriginalKMSecondVAtlasRawTriple
import D5GeoKMOriginalRingHomCycleToCat

/-! Literally specialize the abstract ring-cocycle conversion on
the three separately pinned old triple ring morphisms. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory
open W4Universal UniversalResidual
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasRawTriple
open HigherReconstruction.D5Contact.HROriginalRingHomCycle
universe u
variable (K : Type u) [Field K] [CharZero K] (r s t : Fin 5)

theorem originalVVVRotate_old_cocycle :
    CommRingCat.ofHom (rawCycleRing K t r s) ≫ CommRingCat.ofHom (rawCycleRing K s t r) ≫
      CommRingCat.ofHom (rawCycleRing K r s t) = 𝟙 (CommRingCat.of (SwitchedPivot K r (tripleBand r s t))) :=
  ringHomCycle_toCat (A := SwitchedPivot K r (tripleBand r s t))
    (B := SwitchedPivot K t (tripleBand t r s)) (C := SwitchedPivot K s (tripleBand s t r))
    (rawCycleRing K t r s) (rawCycleRing K s t r) (rawCycleRing K r s t)
    (rawCycle_ring_cocycle K r s t)

#print axioms originalVVVRotate_old_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
