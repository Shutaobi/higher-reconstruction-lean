import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendEvalEquiv21

/-! Right target arrows act on the very same balanced ordinary graph
coend. Evaluation makes the action uniquely determined and the pure
read identifies it with actual right composition on the P_F tensor
factor, including the original degree and object labels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
open DiagonalRight DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (K : S)

def ordinaryGraphCoendRightAct21 {b₀ b₁ : T} {n s m : ℤ} (h : n+s=m) :
    (M.hom b₀ b₁).X s →ₗ[k]
      (OrdinaryGraphCoend21 F K b₁ n →ₗ[k] OrdinaryGraphCoend21 F K b₀ m) where
  toFun g := (ordinaryGraphCoendInsertUnit21 F K b₀ m).comp
    (((times F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl K) h).flip g).comp
      (ordinaryGraphCoendEval21 F K b₁ n))
  map_add' g g' := by
    apply LinearMap.ext
    intro x
    let J := ordinaryGraphCoendInsertUnit21 F K b₀ m
    let A := times F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl K) h
      (ordinaryGraphCoendEval21 F K b₁ n x)
    change J (A (g+g')) = J (A g)+J (A g')
    simp only [map_add]
  map_smul' c g := by
    apply LinearMap.ext
    intro x
    let J := ordinaryGraphCoendInsertUnit21 F K b₀ m
    let A := times F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl K) h
      (ordinaryGraphCoendEval21 F K b₁ n x)
    change J (A (c • g)) = c • J (A g)
    simp only [map_smul]

theorem ordinaryGraphCoendEvalRightAct21 {b₀ b₁ : T} {n s m : ℤ} (h : n+s=m)
    (g : (M.hom b₀ b₁).X s) (x : OrdinaryGraphCoend21 F K b₁ n) :
    ordinaryGraphCoendEval21 F K b₀ m (ordinaryGraphCoendRightAct21 F K h g x) =
      times F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl K) h
        (ordinaryGraphCoendEval21 F K b₁ n x) g :=
  ordinaryGraphCoendEval_rightInverse21 F K b₀ m _

theorem ordinaryGraphCoendRightAct_pure21 (a : S) {b₀ b₁ : T} {p q n s m : ℤ}
    (d : p+q=n) (h : n+s=m) (f : ((rightRepresentable L K).c a).X p)
    (z : (edge F (Sum.inr b₁) (Sum.inl a)).X q) (g : (M.hom b₀ b₁).X s) :
    ordinaryGraphCoendRightAct21 F K h g ((ordinaryGraphCoendBalanceSpan21 F K b₁ n).mkQ
      (ordinaryGraphCoendPure21 F K b₁ a d f z)) =
      (ordinaryGraphCoendBalanceSpan21 F K b₀ m).mkQ
        (ordinaryGraphCoendPure21 F K b₀ a
          (show p+(q+s)=m by omega) f
          (times F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl a) (rfl : q+s=q+s) z g)) := by
  apply (ordinaryGraphCoendEval_leftInverse21 F K b₀ m).injective
  simp only [ordinaryGraphCoendEvalRightAct21,ordinaryGraphCoendEval_mkQ21,
    ordinaryGraphCoendPreEval_pure21]
  exact Table.Graph.assoc F (A:=Sum.inr b₀) (B:=Sum.inr b₁) (C:=Sum.inl a) (D:=Sum.inl K) d h f z g

#print axioms ordinaryGraphCoendRightAct21
#print axioms ordinaryGraphCoendEvalRightAct21
#print axioms ordinaryGraphCoendRightAct_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
end
