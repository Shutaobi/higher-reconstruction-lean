import HROriginalKMPublishedCompletedAmbientLocalAtlas
import D5ActualOriginalWireZeroClosedOrigin

/-! The scalar of the raw projective ambient at the original old
polynomial vertex. Its equality with completed-then-residue is an
equality of the whole original Raw ring hom, not just a point. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular HROriginalKMClosedWireOrigin
universe u
variable (K : Type u) [Field K]

def originalOldRawClosedVertexScalar : HROriginalWireBase.Raw K →+* K :=
  ((originalWireZeroOriginRead K).comp (originalWireZeroCartanQuotient K)).comp
    (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualCompletedAmbientBaseRead_residue_is_old_vertex :
    (residue c).comp (completedAmbientBaseRead K c i hi) = originalOldRawClosedVertexScalar K := by
  apply RingHom.ext
  intro a
  let q : HROriginalWireBase.Raw K →+* HROriginalWireBase.Surface K :=
    Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K)
  change originalWireClosedScalar K c i hi (q a) =
    ((originalWireZeroOriginRead K).comp (originalWireZeroCartanQuotient K)) (q a)
  exact (DFunLike.congr_fun (originalWireZeroOriginRead_same_completed_residue K c i hi) (q a)).symm

#print axioms originalOldRawClosedVertexScalar
#print axioms actualCompletedAmbientBaseRead_residue_is_old_vertex
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
end
