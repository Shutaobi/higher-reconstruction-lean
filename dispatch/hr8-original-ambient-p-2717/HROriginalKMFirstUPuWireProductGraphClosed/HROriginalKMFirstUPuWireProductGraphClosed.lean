import HROriginalKMPrincipalRingScheme
import D5GeoKMOriginalPuFirstWireProductGraphProjectionCore

/-! Closed embedding of the actual entire original U/Pu raw graph frame
into the actual smaller first-wire product. No restriction to D(V). -/
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstUPuWireProductGraphClosed

open W4Universal HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance puFirstWireProductAmbientRing : CommRing (MvPolynomial (Fin 4) (OldUPrincipal K)) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUPrincipal K)

def originalPuFrameToWireProduct (flip : Fin 4 → Bool) :
    Spec (CommRingCat.of (FirstURawWholeFrameCutPu K flip)) ⟶
      Spec (CommRingCat.of (MvPolynomial (Fin 4) (OldUPrincipal K))) :=
  exactSpecMap (originalPuFirstWireProductGraphProjection K flip)

theorem originalPuProduct_graph_closed (flip : Fin 4 → Bool) :
    Topology.IsClosedEmbedding (originalPuFrameToWireProduct K flip).base :=
  PrimeSpectrum.isClosedEmbedding_comap_of_surjective (FirstURawWholeFrameCutPu K flip)
    (originalPuFirstWireProductGraphProjection K flip)
    (originalPuFirstWireProductGraphProjection_surjective K flip)

#print axioms originalPuProduct_graph_closed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstUPuWireProductGraphClosed
