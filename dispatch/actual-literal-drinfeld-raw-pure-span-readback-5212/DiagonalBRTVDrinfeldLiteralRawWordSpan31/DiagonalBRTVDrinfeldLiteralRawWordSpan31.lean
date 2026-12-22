import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordPure31
import HigherReconstruction.DiagonalBRTVDrinfeldGeneratedWordIso31

/-! Actual generation of the image of every literal graded word: the
outer length and marked index direct sums and every inner tensor
factor are eliminated, so the proof is not restricted to pure words.
Surjectivity must describe the genuine given quotient carrier. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31 L Acy)

theorem literalRawBlockEval_generated31 (n : ℕ) :
    ∀ A B q (x : (literalRawBlock31 L Acy n A B q).V),
      Q.ActualWordGenerated31 q (Q.literalRawBlockEval31 n A B q x) := by
  classical
  induction n with
  | zero =>
    intro A B q x
    exact ActualWordGenerated31.source A B q x
  | succ n ih =>
    intro A B q x
    change (⨁ i : literalRawStepIdx31 Acy, literalRawBlockCell31 L Acy n A B q i) at x
    let E := Q.literalRawBlockEval31 (n+1) A B q
    change Q.ActualWordGenerated31 q (E x)
    have z : Q.ActualWordGenerated31 q (E 0) := by
      rw [map_zero]
      exact ActualWordGenerated31.zero A B q
    have ad : ∀ a b, Q.ActualWordGenerated31 q (E a) →
        Q.ActualWordGenerated31 q (E b) → Q.ActualWordGenerated31 q (E (a+b)) := by
      intro a b ha hb
      rw [map_add]
      exact ActualWordGenerated31.add ha hb
    refine DirectSum.induction_on x z ?_ ad
    intro i y
    let J := DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A B q) i
    change Q.ActualWordGenerated31 q (E (J y))
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact z
    | tmul a b =>
      change Q.ActualWordGenerated31 q (Q.literalRawBlockEval31 (n+1) A B q
        (DirectSum.lof k (literalRawStepIdx31 Acy) (literalRawBlockCell31 L Acy n A B q) i (a ⊗ₜ[k] b)))
      rw [literalRawBlockEval_pure31]
      exact ActualWordGenerated31.comp (by omega) (ActualWordGenerated31.source _ _ _ a)
        (ActualWordGenerated31.comp rfl (ActualWordGenerated31.epsilon i.1.val i.1.property)
           (ih A i.1.val i.2 b))
    | add a b ha hb =>
      rw [map_add]
      exact ad _ _ ha hb

theorem literalRawWordEval_generated31 (A B : X) (q : ℤ) (x : literalRawWord31 L Acy A B q) :
    Q.ActualWordGenerated31 q (Q.literalRawWordEval31 A B q x) := by
  classical
  let E := Q.literalRawWordEval31 A B q
  change Q.ActualWordGenerated31 q (E x)
  have z : Q.ActualWordGenerated31 q (E 0) := by
    rw [map_zero]
    exact ActualWordGenerated31.zero A B q
  have ad : ∀ a b, Q.ActualWordGenerated31 q (E a) →
      Q.ActualWordGenerated31 q (E b) → Q.ActualWordGenerated31 q (E (a+b)) := by
    intro a b ha hb
    rw [map_add]
    exact ActualWordGenerated31.add ha hb
  refine DirectSum.induction_on x z ?_ ad
  intro n y
  change Q.ActualWordGenerated31 q (Q.literalRawWordEval31 A B q
    (DirectSum.lof k ℕ (fun n => (literalRawBlock31 L Acy n A B q).V) n y))
  rw [literalRawWordEval31,DirectSum.toModule_lof]
  exact Q.literalRawBlockEval_generated31 n A B q y

def ActualLiteralRawEvalCovers31 : Prop :=
  ∀ A B q, Function.Surjective (Q.literalRawWordEval31 A B q)

theorem actuallyWordSpanned_of_literalRawEval31 (h : Q.ActualLiteralRawEvalCovers31) :
    Q.ActuallyWordSpanned31 := by
  intro A B q x
  obtain ⟨y,rfl⟩ := h A B q x
  exact Q.literalRawWordEval_generated31 A B q y

def exactDrinfeldSameRawWordsIso31 (R : ExactDrinfeldFreeModel31 L Acy)
    (hQ : Q.ActualLiteralRawEvalCovers31) (hR : R.ActualLiteralRawEvalCovers31) :
    StrictWordIso31 Q R :=
  Q.exactDrinfeldSameWordIso31 R (Q.actuallyWordSpanned_of_literalRawEval31 hQ)
    (R.actuallyWordSpanned_of_literalRawEval31 hR)

#print axioms literalRawBlockEval_generated31
#print axioms literalRawWordEval_generated31
#print axioms actuallyWordSpanned_of_literalRawEval31
#print axioms exactDrinfeldSameRawWordsIso31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
