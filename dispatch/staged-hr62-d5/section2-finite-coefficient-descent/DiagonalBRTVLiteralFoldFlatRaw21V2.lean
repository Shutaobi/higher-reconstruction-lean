import HigherReconstruction.DiagonalBRTVEntryFormula
import HigherReconstruction.DiagonalSelectedTwExtraction

/-! Read the flat q-row of the original signed Fold on the same roster.
Every summand has actual integral degree two; the read uses the old
degree-one differential, not cohomology or a replacement table. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights Table.Suffix Table.Suffix.Line
universe u v
variable {k : Type u} {A : Type v} [Field k] [CommRing A]
  (φ : k →+* A) {f : A} {Q : Label f} {G : ℤ → Label f} {n : ℤ}
private abbrev literalFoldFlatTable21 (g : k →+* A) (s : A) := (literal g s).dg
local notation "Λ" => literalFoldFlatTable21 φ f

private def literalFoldRawAdd21 (S T : Label f) (d : ℤ) :
    ((Λ).hom S T).X d →+ Matrix T.down.size.idx S.down.size.idx A where
  toFun := raw φ
  map_zero' := rfl
  map_add' _ _ := rfl

theorem literalFoldFlat_raw21 (C : Fold Λ G Q n) (i j : C.R.I) :
    (G (C.R.level i)).down.D * raw φ (C.q i j) -
      twist 1 (raw φ (C.q i j) * (G (C.R.level j)).down.D) =
      -(∑ t : C.R.I, raw φ (C.q i t) * raw φ (C.q t j)) := by
  let P : C.R.I → ((Λ).hom (G (C.R.level j)) (G (C.R.level i))).X ((1 : ℤ)+1) :=
    fun t => (Λ).m rfl (C.q i t) (C.q t j)
  have htag :
      tag (L:=Λ) (-(∑ t : C.R.I, P t)) =
        -(∑ t : C.R.I, Table.Suffix.Line.mul (tag (C.q i t)) (tag (C.q t j))) := by
    simp only [tag_neg,tag_sum,P,tag_mul]
  have hd : ((Λ).hom (G (C.R.level j)) (G (C.R.level i))).d 1 (C.q i j) =
      -(∑ t : C.R.I, P t) :=
    tag_inj (L:=Λ) ((C.flat i j).trans htag.symm)
  let r := literalFoldRawAdd21 φ (G (C.R.level j)) (G (C.R.level i)) ((1 : ℤ)+1)
  have hr := congrArg r hd
  rw [map_neg,map_sum] at hr
  change raw φ (((Λ).hom (G (C.R.level j)) (G (C.R.level i))).d 1 (C.q i j)) =
    -(∑ t : C.R.I, raw φ (P t)) at hr
  simpa only [entry_d,P,entry_mul] using hr

#print axioms literalFoldFlat_raw21
end HigherReconstruction.PointRecovery.Morita.Z2
end
