import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendSpanD21
import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendPreEvalD21
import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendEval21

/-! Descend the native ordinary tensor differential to the original
balanced coend and compare it with the actual graph edge differential.
No derived tensor or global comparison is used here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
open DiagonalRight DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (K : S) (b : T)

def ordinaryGraphCoendQuotD21 (n : ℤ) :
    OrdinaryGraphCoend21 F K b n →ₗ[k] OrdinaryGraphCoend21 F K b (n+1) :=
  (ordinaryGraphCoendBalanceSpan21 F K b n).liftQ
    ((ordinaryGraphCoendBalanceSpan21 F K b (n+1)).mkQ.comp (ordinaryGraphCoendBareD21 F K b n))
    (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      change (ordinaryGraphCoendBalanceSpan21 F K b (n+1)).mkQ
        (ordinaryGraphCoendBareD21 F K b n x) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (ordinaryGraphCoendBareD_span21 F K b n hx))

theorem ordinaryGraphCoendQuotD_mkQ21 (n : ℤ) (x : OrdinaryGraphCoendBare21 F K b n) :
    ordinaryGraphCoendQuotD21 F K b n ((ordinaryGraphCoendBalanceSpan21 F K b n).mkQ x) =
      (ordinaryGraphCoendBalanceSpan21 F K b (n+1)).mkQ (ordinaryGraphCoendBareD21 F K b n x) := by
  rw [ordinaryGraphCoendQuotD21,Submodule.mkQ_apply,Submodule.liftQ_apply,LinearMap.comp_apply]

theorem ordinaryGraphCoendEval_comm21 (n : ℤ) (x : OrdinaryGraphCoend21 F K b n) :
    ordinaryGraphCoendEval21 F K b (n+1) (ordinaryGraphCoendQuotD21 F K b n x) =
      (edge F (Sum.inr b) (Sum.inl K)).d n (ordinaryGraphCoendEval21 F K b n x) := by
  obtain ⟨w,rfl⟩ := (ordinaryGraphCoendBalanceSpan21 F K b n).mkQ_surjective x
  simp only [ordinaryGraphCoendQuotD_mkQ21,ordinaryGraphCoendEval_mkQ21]
  exact DFunLike.congr_fun (ordinaryGraphCoendPreEvalD_comp21 F K b n) w

#print axioms ordinaryGraphCoendQuotD21
#print axioms ordinaryGraphCoendQuotD_mkQ21
#print axioms ordinaryGraphCoendEval_comm21
end HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
end
