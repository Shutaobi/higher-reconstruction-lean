import HigherReconstruction.DiagonalBRTVLiteralCOSNativeInsertionTag21
import HigherReconstruction.DiagonalBRTVLiteralCOSNativeSignedSplitTag21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarOneBlockDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLeibniz21

/-! The signed evaluation commutes with the differential on each original
one-block generator. This includes the zero block at the empty word, and
does not assert extension to products or to an envelope. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)}
  {f : List (Sigma J) → Letters k B}

theorem normalizedCobDifferential_projectedOneBlock21 (u : Sigma J)
    (st : StrictMinimal (susp J) u m) (w : List (Sigma J)) :
    normalizedCobDifferential21 u st (projectedCobOneBlock21 (k:=k) u w) =
      projectedCobOneBlockLinear21 (k:=k) u (insertionBar (susp J) m (word w)) -
        normalizedBlockMk21 (k:=k) u (rawCobSplitOperator21 k J (word w)) := by
  let π := normalizedBlockMk21 (k:=k) u
  let L : Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J := bareCobOneBlockLinear21 k
  let b := insertionBar (susp J) m (word w)
  let s := rawCobSplitOperator21 k J (word w)
  calc
    _ = normalizedCobDifferential21 u st (projectedCobOneBlockLinear21 u (word w)) :=
      congrArg (normalizedCobDifferential21 u st)
        (projectedCobOneBlockLinear_word21 (k:=k) u w).symm
    _ = π (rawCobDifferential21 m (L (word w))) :=
      normalizedCobDifferential_mk21 u st (L (word w))
    _ = π (L b - s) := congrArg π (rawCobDifferential_oneBlock_word21 m w)
    _ = _ := map_sub π (L b) s

variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

private theorem nativeInsertion_sub_signedSplit21
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) (w : List (Sigma J)) :
    nativeInsertionValue21 Z T st.minimal w - nativeSplitSumValue21 Z T w =
      Y.c.d (degree (susp J) w+1) (blockValue21 Z T w) := by
  let i := degree (susp J) w+1
  let b := nativeInsertionValue21 Z T st.minimal w
  let s := nativeSplitSumValue21 Z T w
  let S : Letters k B := ((splits w).map (fun a => Bridge.bil Z.raw (f a.1) (f a.2))).sum
  have hr : taylor f (insertionBar (susp J) m (word w)) = unary Z.raw (f w) + S :=
    T.relation w
  apply Z.inj (i+1)
  calc
    Z.put (i+1) (b-s) = Z.put (i+1) b - Z.put (i+1) s := map_sub (Z.put (i+1)) b s
    _ = taylor f (insertionBar (susp J) m (word w)) - S :=
      congrArg₂ (fun a s' : Letters k B => a-s')
        (put_nativeInsertionValue21 Z T st.minimal w) (put_nativeSplitSumValue21 Z T w)
    _ = unary Z.raw (f w) := by rw [hr,add_sub_cancel_right]
    _ = unary Z.raw (Z.put i (blockValue21 Z T w)) :=
      congrArg (unary Z.raw) (put_blockValue21 Z T w).symm
    _ = Z.put (i+1) (Y.c.d i (blockValue21 Z T w)) := Z.diff i _

theorem nativeBlockEval_projectedOneBlock_dtag21
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) (w : List (Sigma J)) :
    nativeBlockEval21 Z j T
        (normalizedCobDifferential21 (⟨0,j⟩ : Sigma J) st
          (projectedCobOneBlock21 (k:=k) (⟨0,j⟩ : Sigma J) w)) =
      cornerTag21 Y ((degree (susp J) w+1)+1)
        (Y.c.d (degree (susp J) w+1) (blockValue21 Z T w)) := by
  let u : Sigma J := ⟨0,j⟩
  let i := degree (susp J) w+1
  let t := cornerTag21 Y (i+1)
  let v := nativeBlockEval21 Z j T
  let b := nativeInsertionValue21 Z T st.minimal w
  let s := nativeSplitSumValue21 Z T w
  let qB := projectedCobOneBlockLinear21 (k:=k) u (insertionBar (susp J) m (word w))
  let qS := normalizedBlockMk21 (k:=k) u (rawCobSplitOperator21 k J (word w))
  calc
    _ = v (qB-qS) := congrArg v (normalizedCobDifferential_projectedOneBlock21 u st w)
    _ = v qB - v qS := map_sub v qB qS
    _ = t b - t s :=
      congrArg₂ (fun a s' : CornerTotal21 Y => a-s')
        (cornerTag_nativeInsertionValue21 Z j T st.minimal w).symm
        (cornerTag_nativeSplitSumValue21 Z j T w).symm
    _ = t (b-s) := (map_sub t b s).symm
    _ = _ := congrArg t (nativeInsertion_sub_signedSplit21 Z j T st w)

#print axioms normalizedCobDifferential_projectedOneBlock21
#print axioms nativeInsertion_sub_signedSplit21
#print axioms nativeBlockEval_projectedOneBlock_dtag21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
