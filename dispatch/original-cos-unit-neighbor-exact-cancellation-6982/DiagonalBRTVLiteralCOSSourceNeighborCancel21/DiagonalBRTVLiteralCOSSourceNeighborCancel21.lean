import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBlockDifferential21

/-! At a chosen interior occurrence of the unit, the two actual
degree-one insertion terms cancel in the raw bar word space itself.
The neighboring signed rows come from the same StrictMinimal table. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}

theorem cosInsertAt_single_coefficient21 (m : Ops k (Sigma J))
    (l c r : List (Sigma J)) (a : Sigma J) (t : k) (h : m c = Finsupp.single a t) :
    insertAt (susp J) m (l,c,r) =
      (koszulSign k (degree (susp J) l) * t) • word ((l ++ [a]) ++ r) := by
  rw [insertAt,h,letter_single]
  change koszulSign k (degree (susp J) l) •
    (BarMarked.rightMul (word (k:=k) r)) ((BarMarked.leftMul (word (k:=k) l))
      (t • word [a])) = _
  rw [map_smul,map_smul,smul_smul,BarMarked.leftMul_apply,BarMarked.rightMul_apply,
    ← word_append,← word_append]

theorem cosInteriorUnitInsertions_cancel21 {m : Ops k (Sigma J)} {u : Sigma J}
    (st : StrictMinimal (susp J) u m) (l r : List (Sigma J)) (a b : Sigma J) :
    insertAt (susp J) m (l,[a,u],b::r) +
      insertAt (susp J) m (l++[a],[u,b],r) = 0 := by
  have hr : m [a,u] = Finsupp.single a (koszulSign k (susp J a)) := st.runit a
  have hl : m [u,b] = Finsupp.single b (-1) := st.lunit b
  have hw : ((l++[a])++[b])++r = (l++[a])++(b::r) :=
    List.append_assoc (l++[a]) [b] r
  have ha : degree (susp J) [a] = susp J a := by simp [degree]
  have hd : degree (susp J) (l++[a]) = degree (susp J) l + susp J a :=
    (degree_append (susp J) l [a]).trans (congrArg (degree (susp J) l + ·) ha)
  rw [cosInsertAt_single_coefficient21 m l [a,u] (b::r) a _ hr,
    cosInsertAt_single_coefficient21 m (l++[a]) [u,b] r b (-1) hl,
    hw,hd,koszulSign_add,mul_neg_one,neg_smul,add_neg_cancel]

#print axioms cosInsertAt_single_coefficient21
#print axioms cosInteriorUnitInsertions_cancel21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
