import HROriginalKMFirstUPuWireProductGraphClosed
import D5GeoKMOriginalPuFirstWireProductGraphProjectionMk

/-! The Pu graph projection into the smaller wire product reads back
the actual localized raw graph inclusion on the entire original
Pu-localized ring, not merely on the original generators. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstUPuWireProductGraphClosed

open W4Universal HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance puFirstWireReadProductRing : CommRing (MvPolynomial (Fin 4) (OldUPrincipal K)) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUPrincipal K)
local instance puFirstWireBeforeRing : CommRing (FirstURawWholeResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance puFirstWireBeforeLocalizedRing : CommRing (FirstUSixthWholeAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := firstUProductOriginalPu K)

def originalPuWireProductBeforeRead :
    FirstURawWholeAmbientPu K →+* MvPolynomial (Fin 4) (OldUPrincipal K) :=
  (firstURawOnPuAmbientMap K).comp (firstURawWholePuPresentation K).toRingHom

theorem originalPuWireProduct_comp_raw_read (flip : Fin 4 → Bool) :
    (originalPuFirstWireProductGraphProjection K flip).comp (originalPuWireProductBeforeRead K) =
      ActualGraphCut.localizationCutMap (firstURawWholeDenseRead K flip) (firstURawWholePuDen K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (firstURawWholePuDen K))
  apply RingHom.ext
  intro a
  change originalPuFirstWireProductGraphProjection K flip
    (firstURawOnPuAmbientMap K (firstURawWholePuPresentation K (firstURawWholeAmbientPuRead K a))) =
    ActualGraphCut.localizationCutMap (firstURawWholeDenseRead K flip) (firstURawWholePuDen K)
      (firstURawWholeAmbientPuRead K a)
  rw [firstURawWholePuPresentation_reads, firstURawWholeAmbientPuRead, ActualGraphCut.localizationCutMap_read]
  exact originalPuFirstWireProductGraphProjection_mk K flip a

theorem originalPuWireProduct_over_raw (flip : Fin 4 → Bool) :
    originalPuFrameToWireProduct K flip ≫ exactSpecMap (originalPuWireProductBeforeRead K) =
      exactSpecMap (ActualGraphCut.localizationCutMap (firstURawWholeDenseRead K flip) (firstURawWholePuDen K)) := by
  change exactSpecMap (originalPuFirstWireProductGraphProjection K flip) ≫
    exactSpecMap (originalPuWireProductBeforeRead K) = _
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, originalPuWireProduct_comp_raw_read]

#print axioms originalPuWireProduct_comp_raw_read
#print axioms originalPuWireProduct_over_raw
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstUPuWireProductGraphClosed
