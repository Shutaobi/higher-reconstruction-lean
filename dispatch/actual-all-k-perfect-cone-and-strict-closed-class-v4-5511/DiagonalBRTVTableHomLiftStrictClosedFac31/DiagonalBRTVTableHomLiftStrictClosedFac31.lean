import HigherReconstruction.DiagonalBRTVTableHomLiftRawClassCone31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroStrictReadFacade31

/-! Specialize the already checked Hom-up passage to the actual
closed-class factory before fixing a large native table. Its objects are
literally the specified label function on both sides. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w t b
variable {k : Type u} [Field k] {O : Type w} {D : Type t}
variable [CategoryTheory.Category.{b} D] {T : Table.{u,v,w} k O}

abbrev liftHZeroStrictClosedFac31 (o : D → O)
    (z : ∀ {A B : D}, (A ⟶ B) → T.ZMap (o A) (o B) 0)
    (zi : ∀ A, z (𝟙 A) = ⟨T.id (o A),T.closed (o A)⟩)
    (zm : ∀ {A B C : D} (f : A ⟶ B) (g : B ⟶ C),
      z (f ≫ g) = T.zcomp (zero_add (0:ℤ)) (z g) (z f)) :
    D ⥤ Table.OriginalHZeroObj31 (liftTable T) :=
  T.originalFunctor_of_strictClosedZero31 o z zi zm ⋙ liftTableHZeroUp31 T

theorem liftHZeroStrictClosedFac_map_surj31 (o : D → O)
    (z : ∀ {A B : D}, (A ⟶ B) → T.ZMap (o A) (o B) 0)
    (zi : ∀ A, z (𝟙 A) = ⟨T.id (o A),T.closed (o A)⟩)
    (zm : ∀ {A B C : D} (f : A ⟶ B) (g : B ⟶ C),
      z (f ≫ g) = T.zcomp (zero_add (0:ℤ)) (z g) (z f))
    {A B : D} (h : Function.Surjective (fun f : A ⟶ B => Table.degreeZero (z f))) :
    Function.Surjective ((liftHZeroStrictClosedFac31 o z zi zm).map (X:=A) (Y:=B)) :=
  liftHZero_comp_map_surjective31 (T:=T) (T.originalFunctor_of_strictClosedZero31 o z zi zm) h

theorem liftHZeroStrictClosedFac_cone31 (o : D → O)
    (z : ∀ {A B : D}, (A ⟶ B) → T.ZMap (o A) (o B) 0)
    (zi : ∀ A, z (𝟙 A) = ⟨T.id (o A),T.closed (o A)⟩)
    (zm : ∀ {A B C : D} (f : A ⟶ B) (g : B ⟶ C),
      z (f ≫ g) = T.zcomp (zero_add (0:ℤ)) (z g) (z f))
    {A B : D} (f : A ⟶ B) {Z : O}
    (h : T.ConeOverClass31 (X:=o A) (Y:=o B) (Table.degreeZero (z f)) Z) :
    (liftTable T).ConeOverClass31 (X:=o A) (Y:=o B)
      ((liftHZeroStrictClosedFac31 o z zi zm).map f) Z :=
  liftHZero_comp_coneOverClass31 (T:=T) (T.originalFunctor_of_strictClosedZero31 o z zi zm) f h

#print axioms liftHZeroStrictClosedFac_map_surj31
#print axioms liftHZeroStrictClosedFac_cone31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
