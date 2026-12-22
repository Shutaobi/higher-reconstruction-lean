import HigherReconstruction.DiagonalBRTVOriginalTableClosedHZeroReadback31

/-! Build the original degree-zero category functor from strictly
closed representatives, and consume literal IsIso data through a
generic checked class calculation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w b z
variable {k : Type u} [Field k] {S : Type w} {C : Type b} [CategoryTheory.Category.{z} C]
variable (L : Table.{u,v,w} k S)

def originalFunctor_of_strictClosedZero31 (obj : C → S)
    (F : ∀ {X Y : C}, (X ⟶ Y) → L.ZMap (obj X) (obj Y) 0)
    (hId : ∀ (X : C), F (𝟙 X) = ⟨L.id (obj X),L.closed (obj X)⟩)
    (hComp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      F (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (F g) (F f)) :
    C ⥤ OriginalHZeroObj31 L where
  obj X := ⟨obj X⟩
  map f := degreeZero (F f)
  map_id X := congrArg degreeZero (hId X)
  map_comp f g := (congrArg degreeZero (hComp f g)).trans (L.comp_cls (zero_add (0:ℤ)) (F g) (F f)).symm

#print axioms originalFunctor_of_strictClosedZero31
end HigherReconstruction.PointRecovery.Morita.Table
end
