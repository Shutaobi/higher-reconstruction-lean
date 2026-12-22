import HigherReconstruction.DiagonalBRTVDrinfeld34PublishedLiteralPretriangulated31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroCategoryGlue31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! Compute the family membership on a strict closed map with an abstract
table. Neither the theorem statement nor the proof compares concrete
native category Hom types across the two composed functors. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type (u+1)}
variable {C : Type v} [CategoryTheory.Category.{w} C]

theorem liftedRepresentedFamily_ofStrictClosedZero_read31
    (L : Table.{u,u,u+1} k S) (Mark : S → Prop) (label : C → S)
    (z : ∀ {A B : C}, (A ⟶ B) → L.ZMap (label A) (label B) 0)
    (hi : ∀ A : C, z (𝟙 A) = ⟨L.id (label A),L.closed (label A)⟩)
    (hc : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      z (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (z g) (z f))
    {A B : C} (g : A ⟶ B) :
    ((Table.drinfeld34RepresentedConeFamily31 (liftTable L) Mark).inverseImage
      (liftTableHZeroUp31 L)) ((Table.originalFunctor_of_strictClosedZero31 L label z hi hc).map g) ↔
    ∃ Z : S, (liftTable L).ConeOverClass31
      (liftHZeroEquiv31 L (label A) (label B) (Table.degreeZero (z g))) Z ∧ Mark Z :=
  Iff.rfl

#print axioms liftedRepresentedFamily_ofStrictClosedZero_read31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
