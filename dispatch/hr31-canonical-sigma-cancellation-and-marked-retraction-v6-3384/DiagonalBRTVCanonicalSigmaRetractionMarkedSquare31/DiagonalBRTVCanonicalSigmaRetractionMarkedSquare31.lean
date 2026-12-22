import HigherReconstruction.DiagonalBRTVCanonicalSigmaAdjointMarkedSquare31
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v
variable {C : Type u} [CategoryTheory.Category.{v} C] {X Y P Q : C}

/-- The same marked inclusion and projector force the same retraction. -/
theorem canonicalSigmaRetractionMarkedSquare31
    (α : X ≅ P) (β : Y ≅ Q)
    (i : X ⟶ Y) (p : Y ⟶ X) (j : P ⟶ Q) (r : Q ⟶ P)
    (hi : i ≫ β.hom = α.hom ≫ j)
    (hz : (p ≫ i) ≫ β.hom = β.hom ≫ (r ≫ j))
    (hret : j ≫ r = 𝟙 P) :
    p ≫ α.hom = β.hom ≫ r := by
  have h : (p ≫ α.hom) ≫ j = (β.hom ≫ r) ≫ j := calc
    _ = p ≫ (α.hom ≫ j) := CategoryTheory.Category.assoc _ _ _
    _ = p ≫ (i ≫ β.hom) := congrArg (fun x => p ≫ x) hi.symm
    _ = (p ≫ i) ≫ β.hom := (CategoryTheory.Category.assoc _ _ _).symm
    _ = β.hom ≫ (r ≫ j) := hz
    _ = _ := (CategoryTheory.Category.assoc _ _ _).symm
  calc
    _ = ((p ≫ α.hom) ≫ j) ≫ r := by
      rw [CategoryTheory.Category.assoc, hret, CategoryTheory.Category.comp_id]
    _ = ((β.hom ≫ r) ≫ j) ≫ r := congrArg (fun x => x ≫ r) h
    _ = _ := by rw [CategoryTheory.Category.assoc, hret, CategoryTheory.Category.comp_id]

#print axioms canonicalSigmaRetractionMarkedSquare31
end HigherReconstruction.PointRecovery.Morita
end
