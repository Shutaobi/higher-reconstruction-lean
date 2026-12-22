import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Build a category functor from genuine H⁰ map equations stated
in the underlying actual Table, avoiding dependent structure fields
during applications to a large concrete Hom complex. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w a b
variable {k : Type u} [Field k] {X : Type w} {C : Type a} [CategoryTheory.Category.{b} C]

def originalHZeroFunctorOfClassMaps31 (T : Table.{u,v,w} k X) (obj : X → C)
    (m : ∀ {A B : X}, T.Hom A B 0 → (obj A ⟶ obj B))
    (m_id : ∀ A, m (T.ident A) = 𝟙 (obj A))
    (m_comp : ∀ {A B C : X} (f : T.Hom A B 0) (g : T.Hom B C 0),
       m (T.comp (zero_add (0:ℤ)) g f) = m f ≫ m g) : OriginalHZeroObj31 T ⥤ C where
  obj A := obj A.val
  map {A B} f := m (A:=A.val) (B:=B.val) f
  map_id A := m_id A.val
  map_comp {A B C} f g := m_comp (A:=A.val) (B:=B.val) (C:=C.val) f g

#print axioms originalHZeroFunctorOfClassMaps31
end HigherReconstruction.PointRecovery.Morita.Table
end
