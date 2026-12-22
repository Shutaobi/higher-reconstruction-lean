import HigherReconstruction.DiagonalBRTVLiteralCOSBlockDecode21

/-! Original left-to-right block order. The split list includes the
two empty endpoints; their actual decoded values are zero. The minus
in the differential is forced by the signed ToDG equation, not guessed
from a different bar convention. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower HHPrimitive.Anchor
open FiniteTw
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {u : Sigma J}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (T : ToDG Z u m f)

theorem put_d_blockValue21 (w : List (Sigma J)) :
    Z.put (degree (susp J) w + 1 + 1)
      (Y.c.d (degree (susp J) w + 1) (blockValue21 Z T w)) =
      unary Z.raw (f w) :=
  (Z.diff _ _).symm.trans (congrArg (unary Z.raw) (put_blockValue21 Z T w))

def blockPairRead21 (l r : List (Sigma J)) : Letters k B :=
  let p := degree (susp J) l + 1
  let q := degree (susp J) r + 1
  koszulSign k (p - 1) • Z.put (p + q)
    (Y.m (show p + q = p + q from rfl) (blockValue21 Z T l) (blockValue21 Z T r))

theorem blockPairRead_bil21 (l r : List (Sigma J)) :
    blockPairRead21 Z T l r = Bridge.bil Z.raw (f l) (f r) := by
  calc
    _ = Bridge.bil Z.raw
        (Z.put _ (blockValue21 Z T l)) (Z.put _ (blockValue21 Z T r)) :=
      (Z.mul _ _ _ _).symm
    _ = _ := congrArg₂ (fun x y => Bridge.bil Z.raw x y)
      (put_blockValue21 Z T l) (put_blockValue21 Z T r)

theorem put_d_blockValue_insertion_sub_splits21 (w : List (Sigma J)) :
    Z.put (degree (susp J) w + 1 + 1)
      (Y.c.d (degree (susp J) w + 1) (blockValue21 Z T w)) =
      taylor f (insertionBar (susp J) m (word w)) -
      ((splits w).map fun p => blockPairRead21 Z T p.1 p.2).sum := by
  have hfun : (fun p : List (Sigma J) × List (Sigma J) =>
      blockPairRead21 Z T p.1 p.2) =
      (fun p => Bridge.bil Z.raw (f p.1) (f p.2)) :=
    funext fun p => blockPairRead_bil21 Z T p.1 p.2
  rw [put_d_blockValue21 Z T w, hfun]
  exact eq_sub_iff_add_eq.mpr (T.relation w).symm

#print axioms put_d_blockValue21
#print axioms blockPairRead_bil21
#print axioms put_d_blockValue_insertion_sub_splits21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
