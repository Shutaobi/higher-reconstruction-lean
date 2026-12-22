import HigherReconstruction.DiagonalBRTVTableHomLiftClosedZeroConeRead31

/-! Compose an exact cone test with the literal read while the carrier
is still abstract. The native application receives the concrete
already proved test as a typed argument, not as an inferred middle
proposition of Iff.trans. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type (u+1)}
variable {C : Type v} [CategoryTheory.Category.{w} C]

theorem liftedRepresentedFamily_ofStrictClosedZero_transport31
    (L : Table.{u,u,u+1} k S) (Mark : S → Prop) (label : C → S)
    (z : ∀ {A B : C}, (A ⟶ B) → L.ZMap (label A) (label B) 0)
    (hi : ∀ A : C, z (𝟙 A) = ⟨L.id (label A),L.closed (label A)⟩)
    (hc : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      z (f ≫ g) = L.zcomp (zero_add (0:ℤ)) (z g) (z f))
    {A B : C} (g : A ⟶ B) (P : Prop)
    (test : (∃ Z : S, (liftTable L).ConeOverClass31
      (liftHZeroEquiv31 L (label A) (label B) (Table.degreeZero (z g))) Z ∧ Mark Z) ↔ P) :
    (((Table.drinfeld34RepresentedConeFamily31 (liftTable L) Mark).inverseImage
      (liftTableHZeroUp31 L)).inverseImage
      (Table.originalFunctor_of_strictClosedZero31 L label z hi hc)) g ↔ P :=
  (liftedRepresentedFamily_ofStrictClosedZero_read31 L Mark label z hi hc g).trans test

#print axioms liftedRepresentedFamily_ofStrictClosedZero_transport31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
