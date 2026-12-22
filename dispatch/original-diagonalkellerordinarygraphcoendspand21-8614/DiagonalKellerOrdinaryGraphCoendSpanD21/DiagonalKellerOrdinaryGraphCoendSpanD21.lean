import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendBalanceD21

/-! The existing signed differential of one balance relation extends to
the actual balancing span. No comparison of unrelated quotient ideals
or replacement for the original representable is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
open DiagonalRight DiagonalTower DiagonalWeights

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (K : S) (b : T)

private theorem ordinaryCoend_mem_twist21 {V : Type*} [AddCommGroup V] [Module k V]
    (Q : Submodule k V) (m : ℤ) {x : V} (hx : x ∈ Q) : twist m x ∈ Q := by
  unfold twist
  split
  · exact hx
  · exact Q.neg_mem hx

private theorem balanceVector_mem_span21 {a a' : S} {p s q n : ℤ} (h : p+s+q=n)
    (f : ((rightRepresentable L K).c a).X p) (u : (L.hom a' a).X s)
    (z : (edge F (Sum.inr b) (Sum.inl a')).X q) :
    ordinaryGraphCoendBalanceVector21 F K b h f u z ∈
      ordinaryGraphCoendBalanceSpan21 F K b n := by
  apply Submodule.subset_span
  exact OrdinaryGraphCoendBalanceGenerator21.rel h f u z

theorem ordinaryGraphCoendBareD_mem_generator21 {a a' : S} {p s q n : ℤ} (h : p+s+q=n)
    (f : ((rightRepresentable L K).c a).X p) (u : (L.hom a' a).X s)
    (z : (edge F (Sum.inr b) (Sum.inl a')).X q) :
    ordinaryGraphCoendBareD21 F K b n (ordinaryGraphCoendBalanceVector21 F K b h f u z) ∈
      ordinaryGraphCoendBalanceSpan21 F K b (n+1) := by
  rw [ordinaryGraphCoendBareD_balance21]
  let Q := ordinaryGraphCoendBalanceSpan21 F K b (n+1)
  refine Q.add_mem (Q.add_mem ?_ ?_) ?_
  · exact balanceVector_mem_span21 F K b _ _ _ _
  · exact ordinaryCoend_mem_twist21 Q p (balanceVector_mem_span21 F K b _ _ _ _)
  · exact ordinaryCoend_mem_twist21 Q (p+s) (balanceVector_mem_span21 F K b _ _ _ _)

theorem ordinaryGraphCoendBareD_span21 (n : ℤ) :
    ordinaryGraphCoendBalanceSpan21 F K b n ≤
      (ordinaryGraphCoendBalanceSpan21 F K b (n+1)).comap (ordinaryGraphCoendBareD21 F K b n) := by
  apply Submodule.span_le.2
  rintro x (hx : OrdinaryGraphCoendBalanceGenerator21 F K b n x)
  cases hx with
  | rel h f u z => exact ordinaryGraphCoendBareD_mem_generator21 F K b h f u z

#print axioms ordinaryGraphCoendBareD_mem_generator21
#print axioms ordinaryGraphCoendBareD_span21
end HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
end
