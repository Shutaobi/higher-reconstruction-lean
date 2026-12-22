import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31
import HigherReconstruction.DiagonalSelectedTwExtraction

/-! The actual Fold homotopy at a retract, read in the original literal
matrix slots. The old edge contribution is retained before the signed
conjugation of the child's primitive. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights Table.Suffix
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
  (φ : k →+* A) {f : A} {X Y : Label f} {G : ℤ → Label f} {m n : ℤ}

private theorem rawFoldSlot_add21 (a b : (((literal φ f).dg.hom X X).X (-1))) :
    raw φ (a+b) = raw φ a + raw φ b := rfl

private theorem rawFoldSlot_twist21 (r : ℤ) (a : (((literal φ f).dg.hom X X).X (-1))) :
    raw φ (twist r a) = twist r (raw φ a) := by
  unfold twist
  split <;> rfl

theorem literalFoldBack_raw21 (C : Fold (literal φ f).dg G Y (m-n))
    (e : Edge (literal φ f).dg X Y n) :
    raw φ (C.back e) = raw φ e.h + twist n (raw φ e.b * (raw φ C.h * raw φ e.a)) := by
  simp only [Fold.back,rawFoldSlot_add21,rawFoldSlot_twist21,entry_mul]

#print axioms literalFoldBack_raw21
end HigherReconstruction.PointRecovery.Morita.Z2
end
