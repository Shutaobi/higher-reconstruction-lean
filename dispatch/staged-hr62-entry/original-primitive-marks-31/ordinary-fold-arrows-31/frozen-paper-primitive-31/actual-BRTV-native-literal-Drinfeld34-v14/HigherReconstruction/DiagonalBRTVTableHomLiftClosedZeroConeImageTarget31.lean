import HigherReconstruction.DiagonalBRTVTableHomLiftClosedZeroConeImageDatum31

/-! Freeze the elementary onto comparison, and the equality of the exact
strict image with a pre-existing ordinary denominator, before native
specialization. The final equality of properties is composed abstractly. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {S : Type (u+1)}
variable {C : Type v} [CategoryTheory.Category.{w} C]
variable {L : Table.{u,u,u+1} k S} {Mark : S → Prop}

structure StrictClosedZeroConeImageTarget31 (D : StrictClosedZeroConeImageDatum31 C L Mark)
    (J : C ⥤ Table.OriginalHZeroObj31 L) (W : MorphismProperty C)
    (Q : MorphismProperty (Table.OriginalHZeroObj31 L)) : Prop where
  readProj : D.projection31 = J
  readW : D.W = W
  objOnto : Function.Surjective J.obj
  homOnto : ∀ A B : C, Function.Surjective (J.map : (A ⟶ B) → (J.obj A ⟶ J.obj B))
  readImage : W.map J = Q

theorem StrictClosedZeroConeImageTarget31.representedPullback_eq31
    {D : StrictClosedZeroConeImageDatum31 C L Mark} {J : C ⥤ Table.OriginalHZeroObj31 L}
    {W : MorphismProperty C} {Q : MorphismProperty (Table.OriginalHZeroObj31 L)}
    (H : StrictClosedZeroConeImageTarget31 D J W Q) :
    (Table.drinfeld34RepresentedConeFamily31 (liftTable L) Mark).inverseImage
      (liftTableHZeroUp31 L) = Q :=
  (D.representedPullback_eq_image31 J W H.readProj H.readW H.objOnto H.homOnto).trans H.readImage

#print axioms StrictClosedZeroConeImageTarget31
#print axioms StrictClosedZeroConeImageTarget31.representedPullback_eq31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
