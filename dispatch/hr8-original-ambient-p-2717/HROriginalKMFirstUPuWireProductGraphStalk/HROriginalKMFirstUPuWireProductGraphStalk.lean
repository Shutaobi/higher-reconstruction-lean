import HROriginalKMFirstUPuWireProductGraphClosed
import HROriginalKMNativeQuotientClosed

/-! The actual Pu-wire product graph cut has surjective structure sheaf
stalk maps at all its points, on the very same projection. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstUPuWireProductGraphClosed

open W4Universal HROriginalKMNativeQuotientClosed
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance puFirstWireStalkProductRing : CommRing (MvPolynomial (Fin 4) (OldUPrincipal K)) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUPrincipal K)

theorem originalPuProduct_graph_stalk_surj
    (flip : Fin 4 → Bool) (x : Spec (CommRingCat.of (FirstURawWholeFrameCutPu K flip))) :
    Function.Surjective ((originalPuFrameToWireProduct K flip).stalkMap x).hom :=
  nativeSpec_surjection_stalk _ _ (CommRingCat.ofHom (originalPuFirstWireProductGraphProjection K flip))
    (originalPuFirstWireProductGraphProjection_surjective K flip) x

#print axioms originalPuProduct_graph_stalk_surj
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMFirstUPuWireProductGraphClosed
