import HigherReconstruction.DiagonalKellerOrdinaryGraphCoendEval21

/-! The original representable identity supplies the missing left
inverse on a pure cell of the same balanced graph quotient. The
actual degree casts 0+p=p and p+q=n are both retained. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
open DiagonalRight DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (K : S) (b : T)

private theorem pure_left_cast21 (a : S) {p p' q n : ℤ} (e : p=p')
    (h : p+q=n) (h' : p'+q=n)
    (f : ((rightRepresentable L K).c a).X p) (f' : ((rightRepresentable L K).c a).X p')
    (z : (edge F (Sum.inr b) (Sum.inl a)).X q) (hf : (e ▸ f) = f') :
    ordinaryGraphCoendPure21 F K b a h f z = ordinaryGraphCoendPure21 F K b a h' f' z := by
  subst p'
  subst f'
  rfl

private theorem pure_right_cast21 (a : S) {p q q' n : ℤ} (e : q=q')
    (h : p+q=n) (h' : p+q'=n) (f : ((rightRepresentable L K).c a).X p)
    (z : (edge F (Sum.inr b) (Sum.inl a)).X q) (z' : (edge F (Sum.inr b) (Sum.inl a)).X q')
    (hz : (e ▸ z) = z') :
    ordinaryGraphCoendPure21 F K b a h f z = ordinaryGraphCoendPure21 F K b a h' f z' := by
  subst q'
  subst z'
  rfl

private theorem table_output_cast21 {a c d : S} {p q n : ℤ} (h : p+q=n)
    (f : (L.hom c d).X p) (z : (L.hom a c).X q) :
    (h ▸ L.m (rfl : p+q=p+q) f z) = L.m h f z := by
  subst n
  rfl

private theorem literalRepresentable_unitAct_cast21 (a : S) {p : ℤ}
    (f : ((rightRepresentable L K).c a).X p) :
    (zero_add p ▸ (rightRepresentable L K).act (X:=a) (Y:=K) 0 p (0+p) rfl f (L.id K)) = f :=
  (table_output_cast21 (L:=L) (zero_add p) (L.id K) f).trans (L.unit f).1

private theorem literalGraph_mul_output_cast21 (a : S) {p q n : ℤ} (h : p+q=n)
    (f : ((rightRepresentable L K).c a).X p) (z : (edge F (Sum.inr b) (Sum.inl a)).X q) :
    (h ▸ times F (A:=Sum.inr b) (B:=Sum.inl a) (C:=Sum.inl K) (rfl : p+q=p+q) f z) =
      times F (A:=Sum.inr b) (B:=Sum.inl a) (C:=Sum.inl K) h f z := by
  subst n
  rfl

theorem ordinaryGraphCoendEval_insert_pure21 (a : S) {p q n : ℤ} (h : p+q=n)
    (f : ((rightRepresentable L K).c a).X p) (z : (edge F (Sum.inr b) (Sum.inl a)).X q) :
    ordinaryGraphCoendInsertUnit21 F K b n
      (ordinaryGraphCoendEval21 F K b n ((ordinaryGraphCoendBalanceSpan21 F K b n).mkQ
        (ordinaryGraphCoendPure21 F K b a h f z))) =
      (ordinaryGraphCoendBalanceSpan21 F K b n).mkQ (ordinaryGraphCoendPure21 F K b a h f z) := by
  rw [ordinaryGraphCoendEval_mkQ21,ordinaryGraphCoendPreEval_pure21,ordinaryGraphCoendInsertUnit_val21]
  let Q := ordinaryGraphCoendBalanceSpan21 F K b n
  let h₀ : 0+p+q=n := (congrArg (·+q) (zero_add p)).trans h
  let h₁ : 0+(p+q)=n := (add_assoc 0 p q).symm.trans h₀
  let x := (rightRepresentable L K).act (X:=a) (Y:=K) 0 p (0+p) rfl f (L.id K)
  let y := times F (A:=Sum.inr b) (B:=Sum.inl a) (C:=Sum.inl K) (rfl : p+q=p+q) f z
  let ρ := ordinaryGraphCoendBalanceVector21 F K b h₀ (L.id K) f z
  have hgen : OrdinaryGraphCoendBalanceGenerator21 F K b n ρ := .rel h₀ (L.id K) f z
  have hz : Q.mkQ ρ = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr (Submodule.subset_span hgen)
  have hb : Q.mkQ (ordinaryGraphCoendPure21 F K b a h₀ x z) =
      Q.mkQ (ordinaryGraphCoendPure21 F K b K h₁ (L.id K) y) := by
    apply sub_eq_zero.mp
    have hz' : Q.mkQ (ordinaryGraphCoendPure21 F K b a h₀ x z -
        ordinaryGraphCoendPure21 F K b K h₁ (L.id K) y) = 0 := hz
    rw [map_sub] at hz'
    exact hz'
  have hl : Q.mkQ (ordinaryGraphCoendPure21 F K b a h₀ x z) =
      Q.mkQ (ordinaryGraphCoendPure21 F K b a h f z) :=
    congrArg (fun c : OrdinaryGraphCoendBare21 F K b n => Q.mkQ c)
      (pure_left_cast21 F K b a (zero_add p) h₀ h x f z (literalRepresentable_unitAct_cast21 K a f))
  have hr : Q.mkQ (ordinaryGraphCoendPure21 F K b K h₁ (L.id K) y) =
      Q.mkQ (ordinaryGraphCoendPure21 F K b K (zero_add n) (L.id K)
        (times F (A:=Sum.inr b) (B:=Sum.inl a) (C:=Sum.inl K) h f z)) :=
    congrArg (fun c : OrdinaryGraphCoendBare21 F K b n => Q.mkQ c)
      (pure_right_cast21 F K b K h h₁ (zero_add n) (L.id K) y _
        (literalGraph_mul_output_cast21 F K b a h f z))
  exact hr.symm.trans (hb.symm.trans hl)

#print axioms ordinaryGraphCoendEval_insert_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph.OrdinaryCoend
end
