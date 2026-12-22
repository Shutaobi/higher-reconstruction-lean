import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendUnitBalance21

/-! Extend the original pure identity relation to the same finite
direct-sum/tensor quotient. The inverse is literally insertion of
the original representable unit, not a selected inverse. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
open DiagonalRight DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (K : S) (b : T)

theorem ordinaryGraphCoendEval_leftInverse21 (n : ℤ) :
    Function.LeftInverse (ordinaryGraphCoendInsertUnit21 F K b n)
      (ordinaryGraphCoendEval21 F K b n) := by
  let Q := ordinaryGraphCoendBalanceSpan21 F K b n
  let I := ordinaryGraphCoendInsertUnit21 F K b n
  let E := ordinaryGraphCoendEval21 F K b n
  have hComp : I.comp (E.comp Q.mkQ) = Q.mkQ := by
    apply DirectSum.linearMap_ext
    rintro ⟨a, ⟨⟨p,q⟩,h⟩⟩
    apply TensorProduct.ext'
    intro f z
    change I (E (Q.mkQ (ordinaryGraphCoendPure21 F K b a h f z))) =
      Q.mkQ (ordinaryGraphCoendPure21 F K b a h f z)
    exact ordinaryGraphCoendEval_insert_pure21 F K b a h f z
  intro w
  obtain ⟨c,rfl⟩ := Q.mkQ_surjective w
  exact DFunLike.congr_fun hComp c

def ordinaryGraphCoendEvalEquiv21 (n : ℤ) :
    OrdinaryGraphCoend21 F K b n ≃ₗ[k] (edge F (Sum.inr b) (Sum.inl K)).X n where
  toFun := ordinaryGraphCoendEval21 F K b n
  invFun := ordinaryGraphCoendInsertUnit21 F K b n
  left_inv := ordinaryGraphCoendEval_leftInverse21 F K b n
  right_inv := ordinaryGraphCoendEval_rightInverse21 F K b n
  map_add' := map_add (ordinaryGraphCoendEval21 F K b n)
  map_smul' := map_smul (ordinaryGraphCoendEval21 F K b n)

#print axioms ordinaryGraphCoendEval_leftInverse21
#print axioms ordinaryGraphCoendEvalEquiv21
end HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
end
