import HigherReconstruction.HR67OriginalNativeFirstVertexJet
import HigherReconstruction.HR67OriginalRawChosenFirstLengthRingRead
import HigherReconstruction.GZLiteralAllVertices

/-! The complement of the literal free native vertex in the same
first-length ring is the literal other vertex. Apply the actual
degree-zero and length-one cuts to the native unit-sum identity. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedFiltration CompletedQuotient CompletedGinzburg
open scoped BigOperators Classical
variable (k : Type) [Field k] {J : Type} (q : GradedQuiver (Option Unit) J)

local notation "B₁" => (OriginalNativeFirstJetRing k q)
local notation "T" => (Dual k (Test k (Option Unit) J q))
local notation "δ₁" => (originalNativeFirstVertexJet k q)

theorem originalNativeFirstVertexJet_none_add_some :
    (δ₁ none : B₁) + (δ₁ (some ()) : B₁) = (1 : B₁) := by
  have hraw : vertex (k:=k) (q:=q) none + vertex (q:=q) (some ()) = unit := by
    simpa only [Fintype.sum_option, Fintype.sum_unique] using (unit_sum (k:=k) (q:=q))
  let C : T →ₗ[k] JetQuotient.Jet (pathLength (q:=q)) k 1 :=
    (JetQuotient.cut (pathLength (q:=q)) 1).comp
      ((degreeProjection 0).comp (chart (k:=k) (q:=q)).values.toLinearMap)
  change C (vertex (k:=k) (q:=q) none) + C (vertex (q:=q) (some ())) =
    C (unit (k:=k) (q:=q))
  exact (map_add C _ _).symm.trans (congrArg C hraw)

theorem originalNativeFirstVertexJet_complement_free :
    @Sub.sub B₁ (inferInstance : Sub B₁) (1 : B₁) (δ₁ none) = (δ₁ (some ()) : B₁) := by
  let v : B₁ := δ₁ none
  let w : B₁ := δ₁ (some ())
  have hs : v + w = (1 : B₁) := originalNativeFirstVertexJet_none_add_some k q
  have ha : (1 : B₁) = w + v := hs.symm.trans (add_comm v w)
  change @Sub.sub B₁ (inferInstance : Sub B₁) (1 : B₁) v = w
  exact sub_eq_iff_eq_add.mpr ha

#print axioms originalNativeFirstVertexJet_none_add_some
#print axioms originalNativeFirstVertexJet_complement_free
end HigherReconstruction.FiniteQuotient.Recognition
