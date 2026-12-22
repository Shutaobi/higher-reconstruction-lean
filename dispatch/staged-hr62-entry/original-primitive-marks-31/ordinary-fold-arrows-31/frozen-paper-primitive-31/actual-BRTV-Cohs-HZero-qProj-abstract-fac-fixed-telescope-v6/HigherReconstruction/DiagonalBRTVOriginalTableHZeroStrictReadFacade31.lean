import HigherReconstruction.DiagonalBRTVOriginalTableHZeroFunctorOfStrictRead31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroCategoryGlue31
import Mathlib.CategoryTheory.Whiskering

/-! The strict projection into the original H⁰ category followed by
the class map's ordinary functor is naturally the checked original map
on strict representatives. This is formulated before specializing a
large dependent source or target Hom carrier. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u v w a b c
variable {k : Type u} [Field k] {X : Type w} {D : Type a}
variable [CategoryTheory.Category.{b} X] [CategoryTheory.Category.{c} D]

def originalHZeroFunctorOfStrictRead_fac31 (T : Table.{u,v,w} k X) (Q : X ⥤ D)
    (r : ∀ {A B : X}, (A ⟶ B) → T.ZMap A B 0)
    (r_id : ∀ A, r (𝟙 A) = ⟨T.id A,T.closed A⟩)
    (r_comp : ∀ {A B C : X} (f : A ⟶ B) (g : B ⟶ C),
      r (f ≫ g) = T.zcomp (zero_add (0:ℤ)) (r g) (r f))
    (r_surj : ∀ A B, Function.Surjective (fun f : A ⟶ B => degreeZero (r f)))
    (m : ∀ {A B : X}, T.Hom A B 0 → (Q.obj A ⟶ Q.obj B))
    (m_read : ∀ {A B : X} (f : A ⟶ B), m (degreeZero (r f)) = Q.map f) :
    @originalFunctor_of_strictClosedZero31.{u,v,w,w,b} k _ X X _ T (fun A : X => A)
      (fun {A B} (f : A ⟶ B) => (show T.ZMap A B 0 from @r A B f))
      (fun A => r_id A)
      (fun {A B C} (f : A ⟶ B) (g : B ⟶ C) => @r_comp A B C f g) ⋙
      originalHZeroFunctorOfStrictRead31 T Q r r_id r_comp r_surj m m_read ≅ Q :=
  NatIso.ofComponents (fun A => Iso.refl (Q.obj A)) (by
    intro A B f
    change m (degreeZero (r f)) ≫ 𝟙 (Q.obj B) = 𝟙 (Q.obj A) ≫ Q.map f
    exact (Category.comp_id _).trans ((m_read f).trans (Category.id_comp _).symm))

theorem strictRead_isIso_of_natIso31 {P Q : X ⥤ D} (e : P ≅ Q) {A B : X} (f : A ⟶ B)
    (h : IsIso (Q.map f)) : IsIso (P.map f) := by
  letI := h
  have he : P.map f ≫ (e.app B).hom = (e.app A).hom ≫ Q.map f := e.hom.naturality f
  have hk : P.map f = (e.app A).hom ≫ Q.map f ≫ (e.app B).inv := by
    calc
      _ = (P.map f ≫ (e.app B).hom) ≫ (e.app B).inv := by
        simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
      _ = ((e.app A).hom ≫ Q.map f) ≫ (e.app B).inv :=
        congrArg (fun f => f ≫ (e.app B).inv) he
      _ = _ := Category.assoc _ _ _
  rw [hk]
  infer_instance

#print axioms originalHZeroFunctorOfStrictRead_fac31
#print axioms strictRead_isIso_of_natIso31
end HigherReconstruction.PointRecovery.Morita.Table
end
