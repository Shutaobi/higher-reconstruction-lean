import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroCategoryGlue31

/-! A functor composite reads the actual closed class before dependent
object expansion. The final comparison is heterogeneous because a
category's morphism type is indexed by its source and target labels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open DiagonalClasses (onCycles)
universe u v w a b z
variable {k : Type u} [Field k] {X : Type w} {Y : Type a}
variable {C : Type b} [CategoryTheory.Category.{z} C]
variable (L : Table.{u,v,w} k X) (M : Table.{u,v,a} k Y)

theorem originalFunctorClosedHZero_map31 (D : ClosedHZeroReadback31 L M)
    (obj : C → X) (F : ∀ {A B : C}, (A ⟶ B) → L.ZMap (obj A) (obj B) 0)
    (hId : ∀ (A : C), F (𝟙 A) = ⟨L.id (obj A),L.closed (obj A)⟩)
    (hComp : ∀ {A B C : C} (f : A ⟶ B) (g : B ⟶ C),
      F (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (F g) (F f))
    {A B : C} (f : A ⟶ B) :
    HEq ((originalFunctor_of_strictClosedZero31 L obj F hId hComp ⋙ closedHZeroReadbackFunctor31 D).map f)
      (degreeZero (onCycles (D.chain (obj A) (obj B)) 0 (F f))) :=
  heq_of_eq (closedHZeroReadbackFunctor31_class D (F f))

#print axioms originalFunctorClosedHZero_map31
end HigherReconstruction.PointRecovery.Morita.Table
end
