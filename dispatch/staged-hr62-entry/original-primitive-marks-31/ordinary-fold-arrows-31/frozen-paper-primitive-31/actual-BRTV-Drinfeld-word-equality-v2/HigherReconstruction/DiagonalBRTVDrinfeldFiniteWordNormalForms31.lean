import HigherReconstruction.DiagonalBRTVDrinfeldGeneratedWordIso31

/-! Actual positive-length Drinfeld monomial syntax: a head map,
then the specified epsilon at a marked object, then the shorter
word. Finite normal forms in these words prove real generation;
they are required for each side, not inferred from extend. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped BigOperators
universe u v w
variable {k : Type u} [Field k] {X : Type w}
variable {L : Table.{u,v,w} k X} {Acy : X → Prop}

inductive ActualLiteralWord31 (L : Table.{u,v,w} k X) (Acy : X → Prop) :
    X → X → ℤ → Type (max v w) where
  | short (A B : X) (n : ℤ) (x : (L.hom A B).X n) : ActualLiteralWord31 L Acy A B n
  | attach (A B C : X) (p q : ℤ) (h : Acy B) (x : (L.hom B C).X p)
      (t : ActualLiteralWord31 L Acy A B q) :
      ActualLiteralWord31 L Acy A C (p+(-1+q))

variable (Q : ExactDrinfeldFreeModel31 L Acy)

def actualLiteralWord_eval31 : ∀ {A B : X} {n : ℤ},
    ActualLiteralWord31 L Acy A B n → (Q.dg.hom A B).X n
  | _,_,_,.short A B n x => (Q.ingress.map A B).app n x
  | _,_,_,.attach _ B C p _ h x t =>
      Q.dg.m rfl ((Q.ingress.map B C).app p x)
        (Q.dg.m rfl (Q.epsilon B h) (actualLiteralWord_eval31 t))

theorem actualLiteralWord_eval_generated31 {A B : X} {n : ℤ}
    (w : ActualLiteralWord31 L Acy A B n) :
    Q.ActualWordGenerated31 n (Q.actualLiteralWord_eval31 w) := by
  induction w with
  | short A B n x => exact ActualWordGenerated31.source A B n x
  | attach A B C p q h x t ih =>
    exact ActualWordGenerated31.comp rfl (ActualWordGenerated31.source B C p x)
      (ActualWordGenerated31.comp rfl (ActualWordGenerated31.epsilon B h) ih)

def ActualFiniteWordNormalForms31 : Prop :=
  ∀ A B n (x : (Q.dg.hom A B).X n),
    ∃ (N : ℕ) (a : Fin N → k) (w : Fin N → ActualLiteralWord31 L Acy A B n),
      (∑ i, a i • Q.actualLiteralWord_eval31 (w i)) = x

theorem actuallyWordSpanned_of_finiteNormalForms31 (h : Q.ActualFiniteWordNormalForms31) :
    Q.ActuallyWordSpanned31 := by
  intro A B n x
  obtain ⟨N,a,w,rfl⟩ := h A B n x
  have hmem : (∑ i, a i • Q.actualLiteralWord_eval31 (w i)) ∈ Q.actualWordSubmodule31 A B n := by
    apply Submodule.sum_mem
    intro i hi
    exact ActualWordGenerated31.smul (a i) (Q.actualLiteralWord_eval_generated31 (w i))
  exact hmem

def exactDrinfeldSameFiniteWordsIso31 (R : ExactDrinfeldFreeModel31 L Acy)
    (hQ : Q.ActualFiniteWordNormalForms31) (hR : R.ActualFiniteWordNormalForms31) :
    StrictWordIso31 Q R :=
  Q.exactDrinfeldSameWordIso31 R (Q.actuallyWordSpanned_of_finiteNormalForms31 hQ)
    (R.actuallyWordSpanned_of_finiteNormalForms31 hR)

#print axioms actualLiteralWord_eval31
#print axioms actualLiteralWord_eval_generated31
#print axioms actuallyWordSpanned_of_finiteNormalForms31
#print axioms exactDrinfeldSameFiniteWordsIso31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
