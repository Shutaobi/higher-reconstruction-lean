import HigherReconstruction.DiagonalBRTVOriginalTableHZeroFunctorOfClassMaps31

/-! A genuine class map is functorial when every class is a strict
representative with the checked strict product and unit reads, and
its image reads as the map of one already given ordinary functor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w a b c
variable {k : Type u} [Field k] {X : Type w} {D : Type a}
variable [CategoryTheory.Category.{b} X] [CategoryTheory.Category.{c} D]

def originalHZeroFunctorOfStrictRead31 (T : Table.{u,v,w} k X) (Q : X ⥤ D)
    (r : ∀ {A B : X}, (A ⟶ B) → T.ZMap A B 0)
    (r_id : ∀ A, r (𝟙 A) = ⟨T.id A,T.closed A⟩)
    (r_comp : ∀ {A B C : X} (f : A ⟶ B) (g : B ⟶ C),
      r (f ≫ g) = T.zcomp (zero_add (0:ℤ)) (r g) (r f))
    (r_surj : ∀ A B, Function.Surjective (fun f : A ⟶ B => degreeZero (r f)))
    (m : ∀ {A B : X}, T.Hom A B 0 → (Q.obj A ⟶ Q.obj B))
    (m_read : ∀ {A B : X} (f : A ⟶ B), m (degreeZero (r f)) = Q.map f) :
    Table.OriginalHZeroObj31 T ⥤ D :=
  Table.originalHZeroFunctorOfClassMaps31 T Q.obj m (by
    intro A
    change m (degreeZero (show T.ZMap A A 0 from ⟨T.id A,T.closed A⟩)) = 𝟙 (Q.obj A)
    rw [← r_id A,m_read]
    exact Q.map_id A) (by
    intro A B C x y
    obtain ⟨f,rfl⟩ := r_surj A B x
    obtain ⟨g,rfl⟩ := r_surj B C y
    rw [T.comp_cls,← r_comp f g]
    change m (degreeZero (r (f ≫ g))) = m (degreeZero (r f)) ≫ m (degreeZero (r g))
    exact (m_read (f ≫ g)).trans ((Q.map_comp f g).trans
      (congrArg₂ (fun a b => a ≫ b) (m_read f) (m_read g)).symm))

#print axioms originalHZeroFunctorOfStrictRead31
end HigherReconstruction.PointRecovery.Morita.Table
end
