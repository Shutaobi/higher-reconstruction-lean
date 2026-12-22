import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31
import HigherReconstruction.DiagonalBRTVDrinfeld34RepresentedConeFamilyAtCone31

/-! Read the actual Hom-up map before taking the marked represented-cone
criterion. All dependent endpoint reductions take place at the abstract table. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u t b
variable {k : Type u} [Field k] {X : Type (u+1)} {D : Type t}
variable [CategoryTheory.Category.{b} D] {T : Table.{u,u,u+1} k X}
variable (S₀ : D ⥤ Table.OriginalHZeroObj31 T)

theorem liftHZero_comp_map_eq_explicitClass31 {A B : D} (f : A ⟶ B) :
    (show (liftTable T).Hom (S₀.obj A).val (S₀.obj B).val 0 from
        (S₀ ⋙ liftTableHZeroUp31 T).map f) =
      liftHZeroEquiv31 T (S₀.obj A).val (S₀.obj B).val (S₀.map f) := rfl

theorem drinfeld34RepresentedConeFamily_iff_of_liftedMapCone31
    (mark : X → Prop)
    (stable : ∀ {U V : X}, (liftTable T).Match U V → (mark U ↔ mark V))
    {A B : D} {Z : X} (f : A ⟶ B)
    (h : (liftTable T).ConeOverClass31 (X:=(S₀.obj A).val) (Y:=(S₀.obj B).val)
      (liftHZeroEquiv31 T (S₀.obj A).val (S₀.obj B).val (S₀.map f)) Z) :
    Table.drinfeld34RepresentedConeFamily31 (liftTable T) mark
      ((S₀ ⋙ liftTableHZeroUp31 T).map f) ↔ mark Z := by
  let S := S₀ ⋙ liftTableHZeroUp31 T
  let RepresentsAt (x : (liftTable T).Hom (S₀.obj A).val (S₀.obj B).val 0) : Prop :=
    (liftTable T).ConeOverClass31 (X:=(S₀.obj A).val) (Y:=(S₀.obj B).val) x Z
  have read : RepresentsAt (S.map f) =
      RepresentsAt (liftHZeroEquiv31 T (S₀.obj A).val (S₀.obj B).val (S₀.map f)) :=
    congrArg RepresentsAt (liftHZero_comp_map_eq_explicitClass31 S₀ f)
  have hf : (liftTable T).ConeOverClass31 (X:=(S₀.obj A).val) (Y:=(S₀.obj B).val)
      (S.map f) Z := Eq.mpr read h
  exact Table.drinfeld34RepresentedConeFamily_iff_of_markedCone31
    (liftTable T) mark stable (A:=S.obj A) (B:=S.obj B) (Z:=Z) (S.map f) hf

#print axioms liftHZero_comp_map_eq_explicitClass31
#print axioms drinfeld34RepresentedConeFamily_iff_of_liftedMapCone31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
