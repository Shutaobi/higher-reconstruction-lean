import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Write the lifting property on the fixed raw H⁰ carrier. The composite
functor-map surjectivity type is elaborated only at an abstract table. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w t b
variable {k : Type u} [Field k] {O : Type w} {D : Type t}
variable [CategoryTheory.Category.{b} D] {L : Table.{u,v,w} k O}
variable (S : D ⥤ OriginalHZeroObj31 L)

theorem originalHZeroMap_surjective_of_pointwise31 {A B : D}
    (raw : (A ⟶ B) → L.Hom (S.obj A).val (S.obj B).val 0)
    (read : ∀ f, (show L.Hom (S.obj A).val (S.obj B).val 0 from S.map f) = raw f)
    (hit : ∀ x, ∃ f, raw f = x) :
    Function.Surjective (S.map (X:=A) (Y:=B)) := by
  intro x
  obtain ⟨f, hf⟩ := hit x
  exact ⟨f, (read f).trans hf⟩

#print axioms originalHZeroMap_surjective_of_pointwise31
end HigherReconstruction.PointRecovery.Morita.Table
