import D5ActualOriginalOldBXTargetDense
import D5ActualOriginalIndependentOldDenseScheme
import D5ActualOriginalOldBXLiftOpen

/-! The corresponding double-principal window of the same
independent old closure is dense: it is a nonempty native open
of the already checked irreducible original space. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
open HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] [IsDomain (HROriginalWireBase.Surface K)]

theorem originalOldWireBXLiftIndependent_denseRange :
    DenseRange (originalOldWireBXLiftIndependent K).base := by
  let j := originalOldWireBXLiftIndependent K
  letI : IsOpenImmersion j := originalOldWireBXLiftIndependent_isOpen K
  letI : PreirreducibleSpace (independentOldRawScheme K) :=
    ⟨(independentOldRawScheme_isIrreducible K).2⟩
  have ho : IsOpen (Set.range j.base) := j.isOpenEmbedding.isOpen_range
  obtain ⟨x⟩ := originalOldWireBXSpec_nonempty K
  have hn : (Set.range j.base).Nonempty := ⟨j.base x, x, rfl⟩
  exact ho.dense hn

#print axioms originalOldWireBXLiftIndependent_denseRange
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalOldGenericB
end
