import HigherReconstruction.DiagonalBRTVTableHomLiftRawClassCone31
import HigherReconstruction.DiagonalBRTVDrinfeld34RepresentedConeIso31

/-! A marked represented-cone property is the image of its raw checker
when the original H⁰ ingress is onto on labels and Hom classes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open CategoryTheory
universe u t b
variable {k : Type u} [Field k] {O : Type (u+1)} {D : Type t}
variable [CategoryTheory.Category.{b} D] {T : Table.{u,u,u+1} k O}
variable (S₀ : D ⥤ Table.OriginalHZeroObj31 T)

theorem drinfeld34RepresentedConeFamily_eq_rawImageOfSurj31
    (mark : O → Prop) (W : MorphismProperty D)
    (hObj : Function.Surjective S₀.obj)
    (hHom : ∀ A B : D, Function.Surjective (S₀.map (X:=A) (Y:=B)))
    (check : ∀ {A B : D} (f : A ⟶ B),
      Table.drinfeld34RepresentedConeFamily31 (liftTable T) mark
        ((S₀ ⋙ liftTableHZeroUp31 T).map f) ↔ W f) :
    Table.drinfeld34RepresentedConeFamily31 (liftTable T) mark =
      W.map (S₀ ⋙ liftTableHZeroUp31 T) := by
  let S := S₀ ⋙ liftTableHZeroUp31 T
  let V := Table.drinfeld34RepresentedConeFamily31 (liftTable T) mark
  letI : V.RespectsIso := Table.drinfeld34RepresentedCone_respectsIso31 (liftTable T) mark
  have sObj : Function.Surjective S.obj := by
    rintro ⟨X⟩
    obtain ⟨A, hA⟩ := hObj ⟨X⟩
    exact ⟨A, congrArg (liftTableHZeroUp31 T).obj hA⟩
  change V = W.map S
  apply le_antisymm
  · intro X Y x hx
    obtain ⟨A, rfl⟩ := sObj X
    obtain ⟨B, rfl⟩ := sObj Y
    obtain ⟨f, hf⟩ :=
      liftHZero_comp_map_surjective31 (T:=T) S₀ (hHom A B) x
    subst x
    exact W.map_mem_map S f ((check f).mp hx)
  · refine (MorphismProperty.map_le_iff (F:=S) W V).mpr ?_
    intro A B f hf
    exact (check f).mpr hf

#print axioms drinfeld34RepresentedConeFamily_eq_rawImageOfSurj31
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
