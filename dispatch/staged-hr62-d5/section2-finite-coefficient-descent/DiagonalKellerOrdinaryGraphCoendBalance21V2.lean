import HigherReconstruction.DiagonalGraphTable
import HigherReconstruction.DiagonalKellerRightRepresentableCone
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! One ordinary graded coend input for the *literal* graph of F.
The first tensor factor is the existing rightRepresentable at K; the
second is the actual mixed graph edge. Every summand is an ordinary
k-tensor, and the outer direct sum is finite-support. The only imposed
relations are source-category balancing for the same arrows. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
open DiagonalRight DiagonalTower
open scoped Classical DirectSum TensorProduct
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (K : S) (b : T)

abbrev OrdinaryGraphCoendIndex21 (U : Type w) (n : ℤ) :=
  U × { d : ℤ × ℤ // d.1 + d.2 = n }

abbrev OrdinaryGraphCoendCell21 (n : ℤ) (i : OrdinaryGraphCoendIndex21 S n) :=
  (((rightRepresentable L K).c i.1).X i.2.val.1) ⊗[k]
    ((edge F (Sum.inr b) (Sum.inl i.1)).X i.2.val.2)

abbrev OrdinaryGraphCoendBare21 (n : ℤ) :=
  ⨁ i : OrdinaryGraphCoendIndex21 S n, OrdinaryGraphCoendCell21 F K b n i

def ordinaryGraphCoendPure21 (a : S) {p q n : ℤ} (d : p+q=n)
    (f : ((rightRepresentable L K).c a).X p)
    (z : (edge F (Sum.inr b) (Sum.inl a)).X q) :
    OrdinaryGraphCoendBare21 F K b n :=
  DirectSum.lof k (OrdinaryGraphCoendIndex21 S n) (OrdinaryGraphCoendCell21 F K b n)
    (a,⟨(p,q),d⟩) (f ⊗ₜ[k] z)

def ordinaryGraphCoendPreEval21 (n : ℤ) :
    OrdinaryGraphCoendBare21 F K b n →ₗ[k] (edge F (Sum.inr b) (Sum.inl K)).X n :=
  DirectSum.toModule k (OrdinaryGraphCoendIndex21 S n)
    ((edge F (Sum.inr b) (Sum.inl K)).X n) (fun i =>
      TensorProduct.lift
        (times F (A:=Sum.inr b) (B:=Sum.inl i.1) (C:=Sum.inl K) i.2.property))

theorem ordinaryGraphCoendPreEval_pure21 (a : S) {p q n : ℤ} (d : p+q=n)
    (f : ((rightRepresentable L K).c a).X p)
    (z : (edge F (Sum.inr b) (Sum.inl a)).X q) :
    ordinaryGraphCoendPreEval21 F K b n (ordinaryGraphCoendPure21 F K b a d f z) =
      times F (A:=Sum.inr b) (B:=Sum.inl a) (C:=Sum.inl K) d f z := by
  simp only [ordinaryGraphCoendPure21,ordinaryGraphCoendPreEval21,
    DirectSum.toModule_lof,TensorProduct.lift.tmul]
  let i : OrdinaryGraphCoendIndex21 S n := (a,⟨(p,q),d⟩)
  have hd : i.2.property = d := Subsingleton.elim i.2.property d
  exact congrArg
    (fun e : p+q=n => times F (A:=Sum.inr b) (B:=Sum.inl a) (C:=Sum.inl K) e f z) hd

def ordinaryGraphCoendBalanceVector21 {a a' : S} {p s q n : ℤ} (d : p+s+q=n)
    (f : ((rightRepresentable L K).c a).X p) (u : (L.hom a' a).X s)
    (z : (edge F (Sum.inr b) (Sum.inl a')).X q) :
    OrdinaryGraphCoendBare21 F K b n :=
  ordinaryGraphCoendPure21 F K b a' d
      ((rightRepresentable L K).act (X:=a') (Y:=a) p s (p+s) rfl u f) z -
    ordinaryGraphCoendPure21 F K b a ((add_assoc p s q).symm.trans d) f
      (times F (A:=Sum.inr b) (B:=Sum.inl a') (C:=Sum.inl a) rfl u z)

theorem ordinaryGraphCoendPreEval_balance21 {a a' : S} {p s q n : ℤ} (d : p+s+q=n)
    (f : ((rightRepresentable L K).c a).X p) (u : (L.hom a' a).X s)
    (z : (edge F (Sum.inr b) (Sum.inl a')).X q) :
    ordinaryGraphCoendPreEval21 F K b n
      (ordinaryGraphCoendBalanceVector21 F K b d f u z) = 0 := by
  rw [ordinaryGraphCoendBalanceVector21,map_sub]
  simp only [ordinaryGraphCoendPreEval_pure21]
  apply sub_eq_zero.mpr
  exact Table.Graph.assoc F (A:=Sum.inr b) (B:=Sum.inl a') (C:=Sum.inl a) (D:=Sum.inl K)
    (rfl : p+s=p+s) d f u z

inductive OrdinaryGraphCoendBalanceGenerator21 (n : ℤ) :
    OrdinaryGraphCoendBare21 F K b n → Prop
  | rel {a a' : S} {p s q : ℤ} (d : p+s+q=n)
      (f : ((rightRepresentable L K).c a).X p) (u : (L.hom a' a).X s)
      (z : (edge F (Sum.inr b) (Sum.inl a')).X q) :
      OrdinaryGraphCoendBalanceGenerator21 n
        (ordinaryGraphCoendBalanceVector21 F K b d f u z)

def ordinaryGraphCoendBalanceSpan21 (n : ℤ) :
    Submodule k (OrdinaryGraphCoendBare21 F K b n) :=
  Submodule.span k {w | OrdinaryGraphCoendBalanceGenerator21 F K b n w}

theorem ordinaryGraphCoendBalanceSpan_le_ker21 (n : ℤ) :
    ordinaryGraphCoendBalanceSpan21 F K b n ≤
      LinearMap.ker (ordinaryGraphCoendPreEval21 F K b n) := by
  apply Submodule.span_le.2
  rintro w (hw : OrdinaryGraphCoendBalanceGenerator21 F K b n w)
  cases hw with
  | rel d f u z =>
      exact LinearMap.mem_ker.mpr (ordinaryGraphCoendPreEval_balance21 F K b d f u z)

#print axioms ordinaryGraphCoendPure21
#print axioms ordinaryGraphCoendPreEval_pure21
#print axioms ordinaryGraphCoendPreEval_balance21
#print axioms ordinaryGraphCoendBalanceSpan_le_ker21
end HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
end
