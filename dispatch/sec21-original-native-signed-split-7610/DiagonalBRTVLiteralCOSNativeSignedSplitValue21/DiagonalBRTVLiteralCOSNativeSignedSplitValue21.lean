import HigherReconstruction.DiagonalBRTVLiteralCOSBlockDecode21

/-! The value of one actual signed split site has the target degree
of the differential of the original block. Its coefficient read is
the original binary term of ToDG.relation, including zero endpoints. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {u : Sigma J}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (T : ToDG Z u m f)

theorem nativeSignedSplit_degree21 {w l r : List (Sigma J)} (h : (l,r) ∈ splits w) :
    (degree (susp J) l + 1) + (degree (susp J) r + 1) =
      (degree (susp J) w + 1) + 1 := by
  have hflat : l++r = w := mem_splits.mp h
  have hd : degree (susp J) l + degree (susp J) r = degree (susp J) w :=
    (degree_append (susp J) l r).symm.trans (congrArg (degree (susp J)) hflat)
  omega

def nativeSignedSplitValue21 {w l r : List (Sigma J)} (h : (l,r) ∈ splits w) :
    Y.c.X ((degree (susp J) w + 1) + 1) :=
  koszulSign k (degree (susp J) l + 1 - 1) •
    Y.m (nativeSignedSplit_degree21 h) (blockValue21 Z T l) (blockValue21 Z T r)

private theorem nativeSignedSplit_mulPut21 {p q n : ℤ} (e : p+q=n)
    (x : Y.c.X p) (y : Y.c.X q) :
    Z.put n (koszulSign k (p-1) • Y.m e x y) =
      Bridge.bil Z.raw (Z.put p x) (Z.put q y) := by
  subst n
  exact (map_smul (Z.put (p+q)) (koszulSign k (p-1)) (Y.m rfl x y)).trans (Z.mul p q x y).symm

theorem put_nativeSignedSplitValue21 {w l r : List (Sigma J)} (h : (l,r) ∈ splits w) :
    Z.put ((degree (susp J) w+1)+1) (nativeSignedSplitValue21 Z T h) =
      Bridge.bil Z.raw (f l) (f r) := by
  calc
    _ = Bridge.bil Z.raw
        (Z.put (degree (susp J) l+1) (blockValue21 Z T l))
        (Z.put (degree (susp J) r+1) (blockValue21 Z T r)) :=
      nativeSignedSplit_mulPut21 Z (nativeSignedSplit_degree21 h) (blockValue21 Z T l) (blockValue21 Z T r)
    _ = _ := by simp only [put_blockValue21]

theorem nativeSignedSplitValue_empty21 {w l r : List (Sigma J)} (h : (l,r) ∈ splits w)
    (hz : l=[] ∨ r=[]) : nativeSignedSplitValue21 Z T h = 0 := by
  rcases hz with hl | hr
  · subst l
    let e := nativeSignedSplit_degree21 h
    let y := blockValue21 Z T r
    have hz : Y.m e (0 : Y.c.X (degree (susp J) ([] : List (Sigma J))+1)) y = 0 :=
      LinearMap.congr_fun (map_zero (Y.m e)) y
    change koszulSign k (degree (susp J) ([] : List (Sigma J))+1-1) •
      Y.m e (blockValue21 Z T []) y = 0
    rw [blockValue_empty21,hz,smul_zero]
  · subst r
    let e := nativeSignedSplit_degree21 h
    let x := blockValue21 Z T l
    have hz : Y.m e x (0 : Y.c.X (degree (susp J) ([] : List (Sigma J))+1)) = 0 :=
      map_zero (Y.m e x)
    change koszulSign k (degree (susp J) l+1-1) •
      Y.m e x (blockValue21 Z T []) = 0
    rw [blockValue_empty21,hz,smul_zero]

#print axioms nativeSignedSplit_degree21
#print axioms put_nativeSignedSplitValue21
#print axioms nativeSignedSplitValue_empty21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
