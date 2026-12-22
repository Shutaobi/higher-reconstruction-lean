import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordAttach31
import HigherReconstruction.DiagonalBRTVDrinfeldLiteralRawWordSpan31

/-! Actual reduction of every generated expression to the evaluated
raw finite-support carrier. No assumption of linear independence
or of a previously established model comparison is added. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open scoped DirectSum TensorProduct Classical
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}
variable {L : Table.{u,u+1,u+1} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} L Acy)

theorem literalRawWord_mul_generated_mem31 {B C : X} {p : ℤ} {x : (Q.dg.hom B C).X p}
    (hx : Q.ActualWordGenerated31 p x) :
    ∀ {A : X} {q m : ℤ} (e : p+q=m) {y : (Q.dg.hom A B).X q},
      y ∈ (LinearMap.range (Q.literalRawWordEval31 A B q)) →
        Q.dg.m e x y ∈ (LinearMap.range (Q.literalRawWordEval31 A C m)) := by
  induction hx with
  | source B C p x =>
    intro A q m e y hy
    exact Q.literalRawSource_mul_range31 e x hy
  | epsilon B h =>
    intro A q m e y hy
    exact Q.literalRawEpsilon_mul_range31 e h hy
  | zero B C p =>
    intro A q m e y _
    rw [map_zero,LinearMap.zero_apply]
    exact (LinearMap.range (Q.literalRawWordEval31 A C m)).zero_mem
  | @add B C p x y _ _ hx hy =>
    intro A q m e z hz
    rw [map_add,LinearMap.add_apply]
    exact (LinearMap.range (Q.literalRawWordEval31 A C m)).add_mem (hx e hz) (hy e hz)
  | @smul a B C p x _ hx =>
    intro A q m e y hy
    rw [map_smul,LinearMap.smul_apply]
    exact (LinearMap.range (Q.literalRawWordEval31 A C m)).smul_mem a (hx e hy)
  | @comp B C D p q m e x y _ _ hx hy =>
    intro A r n e' z hz
    rw [Q.dg.assoc e e']
    exact hx _ (hy rfl hz)

theorem literalRawWord_memRange_of_generated31 {A B : X} {q : ℤ}
    {x : (Q.dg.hom A B).X q} (hx : Q.ActualWordGenerated31 q x) :
    x ∈ (LinearMap.range (Q.literalRawWordEval31 A B q)) := by
  have hu := Q.literalRawWordSource_memRange31 A A 0 (L.id A)
  have h := Q.literalRawWord_mul_generated_mem31 hx (add_zero q) hu
  rw [Q.ingress.unit A,(Q.dg.unit x).2] at h
  exact h

theorem literalRawWord_range_eq_wordSubmodule31 (A B : X) (q : ℤ) :
    (LinearMap.range (Q.literalRawWordEval31 A B q)) = Q.actualWordSubmodule31 A B q := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact Q.literalRawWordEval_generated31 A B q y
  · intro hx
    exact Q.literalRawWord_memRange_of_generated31 hx

theorem literalRawWord_onto_of_actualSpanned31 (h : Q.ActuallyWordSpanned31) :
    Q.ActualLiteralRawEvalCovers31 := by
  intro A B q x
  exact Q.literalRawWord_memRange_of_generated31 (h A B q x)

#print axioms literalRawWord_mul_generated_mem31
#print axioms literalRawWord_memRange_of_generated31
#print axioms literalRawWord_range_eq_wordSubmodule31
#print axioms literalRawWord_onto_of_actualSpanned31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
