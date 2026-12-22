import HigherReconstruction.DiagonalBRTVEntryFormula
import HigherReconstruction.DiagonalSelectedTwExtraction

/-! Read the two signed arrow fields of the original literal Fold, on
its own roster. Inclusion products are in degree n+1; projection
products are in degree -n+1 and retain the original outer twist n. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights Table.Suffix Table.Suffix.Line
universe u v
variable {k : Type u} {A : Type v} [Field k] [CommRing A]
  (φ : k →+* A) {f : A} {Q : Label f} {G : ℤ → Label f} {n : ℤ}
private abbrev literalFoldArrowTable21 (g : k →+* A) (s : A) := (literal g s).dg
local notation "Λ" => literalFoldArrowTable21 φ f

private def literalFoldArrowRawAdd21 (S T : Label f) (d : ℤ) :
    ((Λ).hom S T).X d →+ Matrix T.down.size.idx S.down.size.idx A where
  toFun := raw φ
  map_zero' := rfl
  map_add' _ _ := rfl

theorem literalFoldEx_raw21 (C : Fold Λ G Q n) (i : C.R.I) :
    (G (C.R.level i)).down.D * raw φ (C.ex i) -
      twist n (raw φ (C.ex i) * Q.down.D) =
      -(∑ j : C.R.I, raw φ (C.q i j) * raw φ (C.ex j)) := by
  let P : C.R.I → ((Λ).hom Q (G (C.R.level i))).X (n+1) :=
    fun j => (Λ).m (add_comm 1 n) (C.q i j) (C.ex j)
  have ht : tag (L:=Λ) (-(∑ j : C.R.I, P j)) =
      -(∑ j : C.R.I, Table.Suffix.Line.mul (tag (C.q i j)) (tag (C.ex j))) := by
    simp only [tag_neg,tag_sum,P,tag_mul]
  have hd : ((Λ).hom Q (G (C.R.level i))).d n (C.ex i) = -(∑ j : C.R.I, P j) :=
    tag_inj (L:=Λ) ((C.dx i).trans ht.symm)
  let r := literalFoldArrowRawAdd21 φ Q (G (C.R.level i)) (n+1)
  have hr := congrArg r hd
  rw [map_neg,map_sum] at hr
  change raw φ (((Λ).hom Q (G (C.R.level i))).d n (C.ex i)) =
    -(∑ j : C.R.I, raw φ (P j)) at hr
  simpa only [entry_d,P,entry_mul] using hr

theorem literalFoldEp_raw21 (C : Fold Λ G Q n) (i : C.R.I) :
    Q.down.D * raw φ (C.ep i) -
      twist (-n) (raw φ (C.ep i) * (G (C.R.level i)).down.D) =
      twist n (∑ j : C.R.I, raw φ (C.ep j) * raw φ (C.q j i)) := by
  let P : C.R.I → ((Λ).hom (G (C.R.level i)) Q).X (-n+1) :=
    fun j => (Λ).m rfl (C.ep j) (C.q j i)
  have ht : tag (L:=Λ) (twist n (∑ j : C.R.I, P j)) =
      twist n (∑ j : C.R.I, Table.Suffix.Line.mul (tag (C.ep j)) (tag (C.q j i))) := by
    simp only [tag_twist,tag_sum,P,tag_mul]
  have hd : ((Λ).hom (G (C.R.level i)) Q).d (-n) (C.ep i) =
      twist n (∑ j : C.R.I, P j) :=
    tag_inj (L:=Λ) ((C.dp i).trans ht.symm)
  let r := literalFoldArrowRawAdd21 φ (G (C.R.level i)) Q (-n+1)
  have hr := congrArg r hd
  have htw : r (twist n (∑ j : C.R.I, P j)) = twist n (r (∑ j : C.R.I, P j)) := by
    unfold twist
    split
    · rfl
    · exact map_neg r _
  rw [htw,map_sum] at hr
  change raw φ (((Λ).hom (G (C.R.level i)) Q).d (-n) (C.ep i)) =
    twist n (∑ j : C.R.I, raw φ (P j)) at hr
  simpa only [entry_d,P,entry_mul] using hr

#print axioms literalFoldEx_raw21
#print axioms literalFoldEp_raw21
end HigherReconstruction.PointRecovery.Morita.Z2
end
