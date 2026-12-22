import HROriginalKMMarkedP1Native

/-! A map from the existing native relative marked P¹ is determined
by its two actual affine restrictions. This uses its genuine gluing
pushout; the overlap head is read through the left chart. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (R : Type u) [CommRing R]

theorem nativeMarkedP1_hom_ext {Z : Scheme.{u}} (f g : markedP1 R ⟶ Z)
    (h : ∀ b, lineInclude R b ≫ f = lineInclude R b ≫ g) : f = g := by
  apply WidePushout.hom_ext (leg (lineLeft R) (lineRight R)) f g
  · intro b
    cases b
    · exact h false
    · exact h true
  · have he : lineLeft R ≫ lineInclude R false = head (lineLeft R) (lineRight R) :=
      common_chart_agrees (lineLeft R) (lineRight R) false
    change head (lineLeft R) (lineRight R) ≫ f = head (lineLeft R) (lineRight R) ≫ g
    rw [← he, Category.assoc, Category.assoc, h false]

#print axioms nativeMarkedP1_hom_ext
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
