import HigherReconstruction.DiagonalBRTVTableHomLiftRawClassCone31
import HigherReconstruction.DiagonalBRTVDrinfeld34RepresentedConeFamilyAtCone31

/-! Perform Hom-up on an original unraised class cone. The actual map
application and its cone are held on generic carriers until after lifting. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u t b
variable {k : Type u} [Field k] {X : Type (u+1)} {D : Type t}
variable [CategoryTheory.Category.{b} D] {T : Table.{u,u,u+1} k X}
variable (S₀ : D ⥤ Table.OriginalHZeroObj31 T)

theorem drinfeld34RepresentedConeFamily_iff_of_rawMapCone31
    (mark : X → Prop)
    (stable : ∀ {U V : X}, (liftTable T).Match U V → (mark U ↔ mark V))
    {A B : D} {Z : X} (f : A ⟶ B)
    (h : T.ConeOverClass31 (X:=(S₀.obj A).val) (Y:=(S₀.obj B).val) (S₀.map f) Z) :
    Table.drinfeld34RepresentedConeFamily31 (liftTable T) mark
      ((S₀ ⋙ liftTableHZeroUp31 T).map f) ↔ mark Z := by
  let S := S₀ ⋙ liftTableHZeroUp31 T
  exact Table.drinfeld34RepresentedConeFamily_iff_of_markedCone31
    (liftTable T) mark stable (A:=S.obj A) (B:=S.obj B) (Z:=Z) (S.map f)
    (liftHZero_comp_coneOverClass31 (T:=T) S₀ f h)

#print axioms drinfeld34RepresentedConeFamily_iff_of_rawMapCone31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
