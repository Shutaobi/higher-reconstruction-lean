import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendRightAct21
import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendChainEval21

/-! The right action of the actual target category on the same ordinary
balanced graph coend is unital, associative and uses the actual
quotient differential with the right-module Koszul sign. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
open DiagonalRight DiagonalTower DiagonalWeights
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (K : S)

theorem ordinaryGraphCoendRightAct_unit21 (b : T) {n : ℤ} (x : OrdinaryGraphCoend21 F K b n) :
    ordinaryGraphCoendRightAct21 F K (add_zero n) (M.id b) x = x := by
  apply (ordinaryGraphCoendEval_leftInverse21 F K b n).injective
  rw [ordinaryGraphCoendEvalRightAct21]
  exact (Table.Graph.unit F (s:=Sum.inr b) (t:=Sum.inl K) (ordinaryGraphCoendEval21 F K b n x)).2

theorem ordinaryGraphCoendRightAct_assoc21 {b₀ b₁ b₂ : T} {n s q m j : ℤ}
    (h : n+s=m) (d : m+q=j) (g : (M.hom b₁ b₂).X s) (g' : (M.hom b₀ b₁).X q)
    (x : OrdinaryGraphCoend21 F K b₂ n) :
    ordinaryGraphCoendRightAct21 F K d g' (ordinaryGraphCoendRightAct21 F K h g x) =
      ordinaryGraphCoendRightAct21 F K (show n+(s+q)=j by omega) (M.m (rfl : s+q=s+q) g g') x := by
  apply (ordinaryGraphCoendEval_leftInverse21 F K b₀ j).injective
  simp only [ordinaryGraphCoendEvalRightAct21]
  exact Table.Graph.assoc F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inr b₂) (D:=Sum.inl K)
    h d (ordinaryGraphCoendEval21 F K b₂ n x) g g'

theorem ordinaryGraphCoendRightAct_leibniz21 {b₀ b₁ : T} {n s m : ℤ}
    (h : n+s=m) (g : (M.hom b₀ b₁).X s) (x : OrdinaryGraphCoend21 F K b₁ n) :
    ordinaryGraphCoendQuotD21 F K b₀ m (ordinaryGraphCoendRightAct21 F K h g x) =
      ordinaryGraphCoendRightAct21 F K (show n+1+s=m+1 by omega) g
        (ordinaryGraphCoendQuotD21 F K b₁ n x) +
      twist n (ordinaryGraphCoendRightAct21 F K (show n+(s+1)=m+1 by omega) ((M.hom b₀ b₁).d s g) x) := by
  apply (ordinaryGraphCoendEval_leftInverse21 F K b₀ (m+1)).injective
  simp only [ordinaryGraphCoendEval_comm21,ordinaryGraphCoendEvalRightAct21,map_add,twist_map]
  exact Table.Graph.differential F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl K)
    h (ordinaryGraphCoendEval21 F K b₁ n x) g

#print axioms ordinaryGraphCoendRightAct_unit21
#print axioms ordinaryGraphCoendRightAct_assoc21
#print axioms ordinaryGraphCoendRightAct_leibniz21
end HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
end
