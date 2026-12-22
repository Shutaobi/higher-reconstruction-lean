import HigherReconstruction.DiagonalBRTVTypedFunctorMapRead31

/-! Compute the output map and its read in one abstract typed packet,
so a concrete comparison does not re-elaborate its target Hom. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w z r s t p
variable {C : Type u} {D : Type v} {E : Type w} {T : Type z}
  [CategoryTheory.Category.{r} C] [CategoryTheory.Category.{s} D]
  [CategoryTheory.Category.{t} E] [CategoryTheory.Category.{p} T]

structure TypedFunctorMapReadPacket31 (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) where
  arrow : F.obj X ⟶ F.obj Y
  read : typedFunctorMapRead31 F f arrow

def typedFunctorMapReadPacket_after31 (J : C ⥤ D) (E₀ : D ⥤ E) (H : E ⥤ T)
    {X Y : C} (f : X ⟶ Y) (g : (J ⋙ E₀).obj X ⟶ (J ⋙ E₀).obj Y)
    (h : typedFunctorMapRead31 (J ⋙ E₀) f g) :
    TypedFunctorMapReadPacket31 (J ⋙ (E₀ ⋙ H)) f where
  arrow := H.map (X:=(J ⋙ E₀).obj X) (Y:=(J ⋙ E₀).obj Y) g
  read := typedFunctorMapRead_after31 J E₀ H f g h

theorem typedFunctorMapReadPacket_after_arrow31 (J : C ⥤ D) (E₀ : D ⥤ E) (H : E ⥤ T)
    {X Y : C} (f : X ⟶ Y) (g : (J ⋙ E₀).obj X ⟶ (J ⋙ E₀).obj Y)
    (h : typedFunctorMapRead31 (J ⋙ E₀) f g) :
    (typedFunctorMapReadPacket_after31 J E₀ H f g h).arrow =
      H.map (X:=(J ⋙ E₀).obj X) (Y:=(J ⋙ E₀).obj Y) g := rfl

#print axioms typedFunctorMapReadPacket_after31
#print axioms typedFunctorMapReadPacket_after_arrow31
end HigherReconstruction.PointRecovery.Morita
end
