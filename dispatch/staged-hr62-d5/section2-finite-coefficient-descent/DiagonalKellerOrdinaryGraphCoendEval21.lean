import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendBalance21

/-! Take the actual balanced quotient on each old target Hom and degree.
Evaluation descends from the native graph composition. Insertion of
the original identity at K is a linear right inverse pointwise. This
is an ordinary, uncompleted construction; no module differential,
derived tensor, or statement about a Route is asserted. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
open DiagonalRight DiagonalTower
open scoped Classical DirectSum TensorProduct
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (K : S) (b : T)

abbrev OrdinaryGraphCoend21 (n : ℤ) :=
  OrdinaryGraphCoendBare21 F K b n ⧸ ordinaryGraphCoendBalanceSpan21 F K b n

def ordinaryGraphCoendEval21 (n : ℤ) :
    OrdinaryGraphCoend21 F K b n →ₗ[k] (edge F (Sum.inr b) (Sum.inl K)).X n :=
  (ordinaryGraphCoendBalanceSpan21 F K b n).liftQ
    (ordinaryGraphCoendPreEval21 F K b n) (ordinaryGraphCoendBalanceSpan_le_ker21 F K b n)

theorem ordinaryGraphCoendEval_mkQ21 {n : ℤ} (w : OrdinaryGraphCoendBare21 F K b n) :
    ordinaryGraphCoendEval21 F K b n ((ordinaryGraphCoendBalanceSpan21 F K b n).mkQ w) =
      ordinaryGraphCoendPreEval21 F K b n w := by
  rw [ordinaryGraphCoendEval21,Submodule.mkQ_apply,Submodule.liftQ_apply]

def ordinaryGraphCoendInsertUnit21 (n : ℤ) :
    (edge F (Sum.inr b) (Sum.inl K)).X n →ₗ[k] OrdinaryGraphCoend21 F K b n :=
  (ordinaryGraphCoendBalanceSpan21 F K b n).mkQ.comp
    ((DirectSum.lof k (OrdinaryGraphCoendIndex21 S n) (OrdinaryGraphCoendCell21 F K b n)
      (K,⟨(0,n),zero_add n⟩)).comp
      (TensorProduct.mk k (((rightRepresentable L K).c K).X 0)
        ((edge F (Sum.inr b) (Sum.inl K)).X n) (L.id K)))

theorem ordinaryGraphCoendInsertUnit_val21 {n : ℤ}
    (z : (edge F (Sum.inr b) (Sum.inl K)).X n) :
    ordinaryGraphCoendInsertUnit21 F K b n z =
      (ordinaryGraphCoendBalanceSpan21 F K b n).mkQ
        (ordinaryGraphCoendPure21 F K b K (zero_add n) (L.id K) z) :=
  rfl

theorem ordinaryGraphCoendEval_rightInverse21 (n : ℤ) :
    Function.RightInverse (ordinaryGraphCoendInsertUnit21 F K b n)
      (ordinaryGraphCoendEval21 F K b n) := by
  intro z
  change ordinaryGraphCoendEval21 F K b n (ordinaryGraphCoendInsertUnit21 F K b n z) = z
  rw [ordinaryGraphCoendInsertUnit_val21,ordinaryGraphCoendEval_mkQ21,
    ordinaryGraphCoendPreEval_pure21]
  exact (Table.Graph.unit F (s:=Sum.inr b) (t:=Sum.inl K) z).1

#print axioms ordinaryGraphCoendEval21
#print axioms ordinaryGraphCoendEval_mkQ21
#print axioms ordinaryGraphCoendInsertUnit_val21
#print axioms ordinaryGraphCoendEval_rightInverse21
end HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
end
