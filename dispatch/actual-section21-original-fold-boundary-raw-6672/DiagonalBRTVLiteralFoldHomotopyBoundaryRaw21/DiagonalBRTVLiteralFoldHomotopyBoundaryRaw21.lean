import HigherReconstruction.DiagonalBRTVEntryFormula
import HigherReconstruction.DiagonalSelectedTwExtraction

/-! Undo the degree-zero tag on the exact original Fold.dh. The endpoint
is the actual finite return defect with the original identity, and the
differential starts at the given primitive, not a new witness. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open Table.Suffix Table.Suffix.Line
universe u v
variable {k : Type u} {A : Type v} [Field k] [CommRing A]
  (φ : k →+* A) {F : A} {Q : Label F} {G : ℤ → Label F} {n : ℤ}

theorem literalFoldHomotopyBoundary_raw21 (C : Fold (literal φ F).dg G Q n) :
    raw φ (q:=Q) (r:=Q) (n:=0) (((literal φ F).dg.hom Q Q).d (-1) C.h) =
      raw φ (q:=Q) (r:=Q) (n:=0)
        ((∑ i : C.R.I, (literal φ F).dg.m (neg_add_cancel n) (C.ep i) (C.ex i)) -
          (literal φ F).dg.id Q) := by
  let P : C.R.I → ((literal φ F).dg.hom Q Q).X 0 :=
    fun i => (literal φ F).dg.m (neg_add_cancel n) (C.ep i) (C.ex i)
  have ht :
      tag (L:=(literal φ F).dg) (n:=0) ((∑ i : C.R.I, P i) - (literal φ F).dg.id Q) =
        (∑ i : C.R.I, Table.Suffix.Line.mul (tag (C.ep i)) (tag (C.ex i))) -
          tag ((literal φ F).dg.id Q) := by
    simp only [tag_sub,tag_sum,P,tag_mul]
  have hd : ((literal φ F).dg.hom Q Q).d (-1) C.h =
      (∑ i : C.R.I, P i) - (literal φ F).dg.id Q :=
    tag_inj (L:=(literal φ F).dg) (n:=0) (C.dh.trans ht.symm)
  exact congrArg (raw φ (q:=Q) (r:=Q) (n:=0)) hd

#print axioms literalFoldHomotopyBoundary_raw21
end HigherReconstruction.PointRecovery.Morita.Z2
end
