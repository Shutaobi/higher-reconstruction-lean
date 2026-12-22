import D5ActualOriginalOldKarDecompositionMark

/-! Complete the two literal blocks of a supplied old O-plus-complement
decomposition, and read the same old O arrows after a given marked iso.
This says nothing about splitting an old self-extension. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas

universe u
variable (K : Type u) [Field K] [CharZero K]
variable {P U C : (independentOldRawScheme K).Modules}
local notation "O₀" => nativeStructureModule (independentOldRawScheme K)

def nativeD5OriginalOldKarComplementInclusion (e : P ≅ (O₀ ⨯ C)) : C ⟶ P :=
  Limits.prod.lift (0 : C ⟶ O₀) (𝟙 C) ≫ e.inv

def nativeD5OriginalOldKarComplementProjection (e : P ≅ (O₀ ⨯ C)) : P ⟶ C :=
  e.hom ≫ Limits.prod.snd

theorem nativeD5OriginalOldKarDecomposition_twoBlocks (e : P ≅ (O₀ ⨯ C)) :
    (nativeD5OriginalOldKarDecompositionProjection K e ≫
        nativeD5OriginalOldKarDecompositionUnit K e) +
      (nativeD5OriginalOldKarComplementProjection K e ≫
        nativeD5OriginalOldKarComplementInclusion K e) = 𝟙 P := by
  apply (cancel_mono e.hom).mp
  apply Limits.prod.hom_ext
  all_goals
    simp [nativeD5OriginalOldKarDecompositionProjection,
      nativeD5OriginalOldKarDecompositionUnit, nativeD5OriginalOldKarComplementProjection,
      nativeD5OriginalOldKarComplementInclusion, Category.assoc, Preadditive.add_comp]

theorem nativeD5OriginalOldKarDecomposition_transport_reads
    (e : P ≅ (O₀ ⨯ C)) (b : P ≅ U) (j : O₀ ⟶ U) (p : U ⟶ O₀)
    (hj : nativeD5OriginalOldKarDecompositionUnit K e ≫ b.hom = j)
    (hp : b.hom ≫ p = nativeD5OriginalOldKarDecompositionProjection K e) :
    nativeD5OriginalOldKarDecompositionUnit K (b.symm.trans e) = j ∧
      nativeD5OriginalOldKarDecompositionProjection K (b.symm.trans e) = p := by
  constructor
  · change Limits.prod.lift (𝟙 O₀) (0 : O₀ ⟶ C) ≫ (e.inv ≫ b.hom) = j
    rw [← Category.assoc]
    exact hj
  · change (b.inv ≫ e.hom) ≫ Limits.prod.fst = p
    rw [Category.assoc]
    change b.inv ≫ nativeD5OriginalOldKarDecompositionProjection K e = p
    rw [← hp, Iso.inv_hom_id_assoc]

#print axioms nativeD5OriginalOldKarDecomposition_twoBlocks
#print axioms nativeD5OriginalOldKarDecomposition_transport_reads
end HigherReconstruction.D5ActualAffine
end
