import HROriginalKMSecondVAtlasRawTriple

/-! Category-level composition of the three true old triple
rotations, on the same ordered original rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasRawTriple
universe u
variable (K : Type u) [Field K] [CharZero K] (r s t : Fin 5)

theorem originalVVVRotate_old_cocycle :
    CommRingCat.ofHom (rawCycleRing K t r s) ≫ CommRingCat.ofHom (rawCycleRing K s t r) ≫
      CommRingCat.ofHom (rawCycleRing K r s t) = 𝟙 (CommRingCat.of (SwitchedPivot K r (tripleBand r s t))) :=
  CommRingCat.hom_ext (rawCycle_ring_cocycle K r s t)

#print axioms originalVVVRotate_old_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
