import Mathlib.AlgebraicGeometry.Gluing

/-! Descend from the *given* literal Scheme.GlueData, using its
multicoequalizer. No transport through chosen pullbacks of a cover
of an already glued object. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeGlueDescend
universe u

variable (D : Scheme.GlueData.{u}) {W : Scheme.{u}}
variable (m : ∀ a : D.J, D.U a ⟶ W)
variable (h : ∀ a b : D.J, D.f a b ≫ m a = (D.t a b ≫ D.f b a) ≫ m b)

def nativeGlueDescend : D.glued ⟶ W := by
  fapply Multicoequalizer.desc
  · exact m
  · rintro ⟨a, b⟩
    exact h a b

theorem nativeGlueDescend_reads (a : D.J) : D.ι a ≫ nativeGlueDescend D m h = m a :=
  Multicoequalizer.π_desc _ _ _ _ _

#print axioms nativeGlueDescend_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeGlueDescend
