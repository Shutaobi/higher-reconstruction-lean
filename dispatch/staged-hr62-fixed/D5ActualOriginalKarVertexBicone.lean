import D5ActualOriginalKarFixedVertices
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! The actual chosen U itself is the bilimit of the six specifically
marked fixed sheaves, with the literal kernel legs and no new model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules}
variable (D : NativeActualOriginalKarMarkedChoice U)

def nativeActualOriginalKarVertexBicone :
    Bicone (nativeActualOriginalKarVertexSummand D) where
  pt := U
  ι := nativeActualOriginalKarVertexInclusion D
  π := nativeActualOriginalKarVertexProjection D
  ι_π i j := by
    by_cases h : i = j
    · subst j
      rw [dif_pos rfl, eqToHom_refl]
      exact nativeActualOriginalKarVertexSplit D i
    · rw [dif_neg h]
      exact nativeActualOriginalKarVertexCross D h

def nativeActualOriginalKarVertexBicone_bilimit :
    (nativeActualOriginalKarVertexBicone D).IsBilimit :=
  isBilimitOfTotal (nativeActualOriginalKarVertexBicone D)
    (nativeActualOriginalKarVertexSum D)

#print axioms nativeActualOriginalKarVertexBicone
#print axioms nativeActualOriginalKarVertexBicone_bilimit
end HigherReconstruction.D5ActualAffine
end
