import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendBalanceD21

/-! Evaluation intertwines the already defined ordinary tensor
differential with the actual graph edge differential. The pure tensor
identity is Graph.differential; the extension is on the literal finite
direct sum and its actual tensor cells. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
open DiagonalRight DiagonalTower DiagonalWeights
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (K : S) (b : T)

theorem ordinaryGraphCoendPreEvalD_pure21 (a : S) {p q n : ℤ} (h : p+q=n)
    (f : ((rightRepresentable L K).c a).X p) (z : (edge F (Sum.inr b) (Sum.inl a)).X q) :
    ordinaryGraphCoendPreEval21 F K b (n+1)
        (ordinaryGraphCoendBareD21 F K b n (ordinaryGraphCoendPure21 F K b a h f z)) =
      (edge F (Sum.inr b) (Sum.inl K)).d n
        (ordinaryGraphCoendPreEval21 F K b n (ordinaryGraphCoendPure21 F K b a h f z)) := by
  simp only [ordinaryGraphCoendBareD_pure21,map_add,twist_map,ordinaryGraphCoendPreEval_pure21]
  exact (Table.Graph.differential F (A:=Sum.inr b) (B:=Sum.inl a) (C:=Sum.inl K) h f z).symm

theorem ordinaryGraphCoendPreEvalD_comp21 (n : ℤ) :
    (ordinaryGraphCoendPreEval21 F K b (n+1)).comp (ordinaryGraphCoendBareD21 F K b n) =
      ((edge F (Sum.inr b) (Sum.inl K)).d n).comp (ordinaryGraphCoendPreEval21 F K b n) := by
  apply DirectSum.linearMap_ext
  rintro ⟨a, ⟨⟨p,q⟩,h⟩⟩
  apply TensorProduct.ext'
  intro f z
  exact ordinaryGraphCoendPreEvalD_pure21 F K b a h f z

#print axioms ordinaryGraphCoendPreEvalD_pure21
#print axioms ordinaryGraphCoendPreEvalD_comp21
end HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
end
