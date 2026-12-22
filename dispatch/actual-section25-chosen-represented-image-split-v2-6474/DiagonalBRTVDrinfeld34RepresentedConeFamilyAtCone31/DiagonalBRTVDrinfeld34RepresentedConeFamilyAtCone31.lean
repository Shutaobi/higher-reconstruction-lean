import HigherReconstruction.DiagonalBRTVDrinfeld34PublishedLiteralPretriangulated31
import HigherReconstruction.DiagonalBRTVNativeConeTestUniqueClass31

/-! Read the marked represented denominator from a supplied actual cone
of a fixed wrapped H⁰ arrow. No particular model's Hom needs unfolding. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
universe u
variable {k : Type u} [Field k] {X : Type (u+1)}

theorem drinfeld34RepresentedConeFamily_iff_of_markedCone31
    (L : Table.{u,u+1,u+1} k X) (mark : X → Prop)
    (stable : ∀ {U V : X}, L.Match U V → (mark U ↔ mark V))
    {A B : OriginalHZeroObj31 L} {Z : X} (x : A ⟶ B)
    (hx : L.ConeOverClass31 (X:=A.val) (Y:=B.val) x Z) :
    drinfeld34RepresentedConeFamily31 L mark x ↔ mark Z := by
  change (∃ U : X, L.ConeOverClass31 (X:=A.val) (Y:=B.val) x U ∧ mark U) ↔ mark Z
  constructor
  · rintro ⟨U, hu, hm⟩
    obtain ⟨m⟩ := coneOverClass_match31 (L:=L) x hu hx
    exact (stable m).mp hm
  · intro hz
    exact ⟨Z, hx, hz⟩

#print axioms drinfeld34RepresentedConeFamily_iff_of_markedCone31
end HigherReconstruction.PointRecovery.Morita.Table
