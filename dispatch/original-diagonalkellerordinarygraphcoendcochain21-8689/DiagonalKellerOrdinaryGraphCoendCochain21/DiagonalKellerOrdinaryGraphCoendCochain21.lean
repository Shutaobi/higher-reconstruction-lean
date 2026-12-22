import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendEvalEquiv21
import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendChainEval21

/-! Square-zero for the same descended ordinary graph differential.
The proof uses the already constructed evaluation injection and its
actual differential square. It does not identify a derived tensor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
open DiagonalRight DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (K : S) (b : T)

theorem ordinaryGraphCoendQuotD_sq21 (n : ℤ) (x : OrdinaryGraphCoend21 F K b n) :
    ordinaryGraphCoendQuotD21 F K b (n+1) (ordinaryGraphCoendQuotD21 F K b n x) = 0 := by
  have hInj : Function.Injective (ordinaryGraphCoendEval21 F K b ((n+1)+1)) :=
    (ordinaryGraphCoendEval_leftInverse21 F K b ((n+1)+1)).injective
  apply hInj
  calc
    _ = (edge F (Sum.inr b) (Sum.inl K)).d (n+1)
        (ordinaryGraphCoendEval21 F K b (n+1) (ordinaryGraphCoendQuotD21 F K b n x)) :=
      ordinaryGraphCoendEval_comm21 F K b (n+1) (ordinaryGraphCoendQuotD21 F K b n x)
    _ = (edge F (Sum.inr b) (Sum.inl K)).d (n+1)
        ((edge F (Sum.inr b) (Sum.inl K)).d n (ordinaryGraphCoendEval21 F K b n x)) :=
      congrArg ((edge F (Sum.inr b) (Sum.inl K)).d (n+1)) (ordinaryGraphCoendEval_comm21 F K b n x)
    _ = 0 := (edge F (Sum.inr b) (Sum.inl K)).dd n (ordinaryGraphCoendEval21 F K b n x)
    _ = _ := (map_zero (ordinaryGraphCoendEval21 F K b ((n+1)+1))).symm

def ordinaryGraphCoendCochain21 : Cochain.{u,max u v w} k where
  X := OrdinaryGraphCoend21 F K b
  group n := inferInstanceAs (AddCommGroup (OrdinaryGraphCoend21 F K b n))
  module n := inferInstanceAs (Module k (OrdinaryGraphCoend21 F K b n))
  d := ordinaryGraphCoendQuotD21 F K b
  dd := ordinaryGraphCoendQuotD_sq21 F K b

#print axioms ordinaryGraphCoendQuotD_sq21
#print axioms ordinaryGraphCoendCochain21
end HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
end
