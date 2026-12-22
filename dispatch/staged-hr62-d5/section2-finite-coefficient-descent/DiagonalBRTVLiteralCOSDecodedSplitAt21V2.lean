import HigherReconstruction.DiagonalBRTVLiteralCOSBlockDifferential21

/-! All actual split products of w land in one target component
degree(w)+2. The order is prefix first, suffix second, as in ToDG. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {u : Sigma J}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (T : ToDG Z u m f)

theorem blockSplitDegree21 (w l r : List (Sigma J)) (h : l ++ r = w) :
    (degree (susp J) l + 1) + (degree (susp J) r + 1) =
      degree (susp J) w + 1 + 1 := by
  have e := congrArg (degree (susp J)) h
  rw [degree_append] at e
  omega

private theorem putCornerReindex21 {p q : ℤ} (e : p=q) (x : Y.c.X p) :
    Z.put q (cast (congrArg Y.c.X e) x) = Z.put p x := by
  cases e
  rfl

def decodedSplitAt21 (w l r : List (Sigma J)) :
    Y.c.X (degree (susp J) w + 1 + 1) :=
  if h : l ++ r = w then
    koszulSign k (degree (susp J) l + 1 - 1) •
      cast (congrArg Y.c.X (blockSplitDegree21 w l r h))
        (Y.m rfl (blockValue21 Z T l) (blockValue21 Z T r))
  else 0

theorem put_decodedSplitAt21 (w l r : List (Sigma J)) (h : (l,r) ∈ splits w) :
    Z.put (degree (susp J) w + 1 + 1) (decodedSplitAt21 Z T w l r) =
      blockPairRead21 Z T l r := by
  simp only [decodedSplitAt21,dif_pos (mem_splits.mp h),map_smul,blockPairRead21]
  exact congrArg (fun z : Letters k B => koszulSign k (degree (susp J) l + 1 - 1) • z)
    (putCornerReindex21 Z (blockSplitDegree21 w l r (mem_splits.mp h))
      (Y.m rfl (blockValue21 Z T l) (blockValue21 Z T r)))

private theorem blockListMapOnMembers21 {P Q : Type} (xs : List P) (F G : P → Q)
    (h : ∀ p ∈ xs, F p = G p) : xs.map F = xs.map G := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.map_cons,List.map_cons,h p List.mem_cons_self,
      ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

theorem put_decodedSplitSum21 (w : List (Sigma J)) :
    Z.put (degree (susp J) w + 1 + 1)
      ((splits w).map fun p => decodedSplitAt21 Z T w p.1 p.2).sum =
      ((splits w).map fun p => blockPairRead21 Z T p.1 p.2).sum := by
  rw [map_list_sum,List.map_map]
  exact congrArg (fun xs : List (Letters k B) => xs.sum)
    (blockListMapOnMembers21 (splits w) _ _
      (fun p hp => put_decodedSplitAt21 Z T w p.1 p.2 hp))

#print axioms blockSplitDegree21
#print axioms put_decodedSplitAt21
#print axioms put_decodedSplitSum21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
