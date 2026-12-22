import D5ActualIndependentOldWireSixCover
import D5ActualStructureModuleFiniteProjective
import D5ActualModuleProductSectionPreimage

/-! On the literal pre-arc resolution, an actual decomposition of
the same supplied old U as O_Y plus its complement gives its O
inclusion, projection and projector. We use the native finite
product (the biproduct in ordinary sheaves of modules). The
Karmazyn application must separately supply the chosen U and its
decomposition. This does not assume or assert that an arbitrary
self-extension of U splits, or identify a CBH vertex. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K]
variable {U V : (independentOldRawScheme K).Modules}
local notation "O₀" => nativeStructureModule (independentOldRawScheme K)

def nativeD5OriginalOldKarDecompositionUnit (e : U ≅ (O₀ ⨯ V)) : O₀ ⟶ U :=
  Limits.prod.lift (𝟙 O₀) (0 : O₀ ⟶ V) ≫ e.inv

def nativeD5OriginalOldKarDecompositionProjection (e : U ≅ (O₀ ⨯ V)) : U ⟶ O₀ :=
  e.hom ≫ Limits.prod.fst

theorem nativeD5OriginalOldKarDecomposition_unit_projection (e : U ≅ (O₀ ⨯ V)) :
    nativeD5OriginalOldKarDecompositionUnit K e ≫
      nativeD5OriginalOldKarDecompositionProjection K e = 𝟙 O₀ := by
  unfold nativeD5OriginalOldKarDecompositionUnit nativeD5OriginalOldKarDecompositionProjection
  rw [Category.assoc, Iso.inv_hom_id_assoc, Limits.prod.lift_fst]

def nativeD5OriginalOldKarDecompositionMark (e : U ≅ (O₀ ⨯ V)) : End U :=
  nativeD5OriginalOldKarDecompositionProjection K e ≫
    nativeD5OriginalOldKarDecompositionUnit K e

theorem nativeD5OriginalOldKarDecomposition_mark_idempotent (e : U ≅ (O₀ ⨯ V)) :
    nativeD5OriginalOldKarDecompositionMark K e ≫ nativeD5OriginalOldKarDecompositionMark K e =
      nativeD5OriginalOldKarDecompositionMark K e := by
  let p := nativeD5OriginalOldKarDecompositionProjection K e
  let j := nativeD5OriginalOldKarDecompositionUnit K e
  have h : j ≫ p = 𝟙 O₀ := nativeD5OriginalOldKarDecomposition_unit_projection K e
  change (p ≫ j) ≫ (p ≫ j) = p ≫ j
  calc
    _ = p ≫ (j ≫ p) ≫ j := by simp only [Category.assoc]
    _ = _ := by rw [h, Category.id_comp]

#print axioms nativeD5OriginalOldKarDecomposition_unit_projection
#print axioms nativeD5OriginalOldKarDecomposition_mark_idempotent
end HigherReconstruction.D5ActualAffine
end
