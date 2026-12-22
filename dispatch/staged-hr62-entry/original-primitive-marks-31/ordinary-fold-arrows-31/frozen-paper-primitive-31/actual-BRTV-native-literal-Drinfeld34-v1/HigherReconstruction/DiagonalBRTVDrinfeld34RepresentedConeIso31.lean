import HigherReconstruction.DiagonalBRTVDrinfeld34PublishedLiteralPretriangulated31
import HigherReconstruction.DiagonalBRTVConeOverClassWrappedArrowIso31

/-! The named denominator is stable under isomorphisms of actual H⁰
arrows. Keep the same represented cone label and the same mark. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}

theorem drinfeld34RepresentedCone_respectsIso31 (L : Table.{u,u+1,u+1} k X) (B : X → Prop) :
    (drinfeld34RepresentedConeFamily31 L B).RespectsIso := by
  apply MorphismProperty.RespectsIso.of_respects_arrow_iso
  intro f g e h
  obtain ⟨Z,hZ,hB⟩ := h
  have e' : _root_.CategoryTheory.Arrow.mk f.hom ≅ _root_.CategoryTheory.Arrow.mk g.hom := by
    cases f
    cases g
    exact e
  exact ⟨Z,coneOverClass_of_wrappedArrowIso31 (L:=L) e' hZ,hB⟩

#print axioms drinfeld34RepresentedCone_respectsIso31
end HigherReconstruction.PointRecovery.Morita.Table
end
