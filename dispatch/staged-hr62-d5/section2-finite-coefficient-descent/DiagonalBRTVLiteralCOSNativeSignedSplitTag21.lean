import HigherReconstruction.DiagonalBRTVLiteralCOSNativeSignedSplitSum21
import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalProjectionTags21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarSplitTensor21

/-! The single target tag of the original signed split sum. Each
side uses the same ordered split list with the same membership
proof at each paired term. No insertion or chain comparison is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

theorem cornerTag_nativeSplitSumValue21 (w : List (Sigma J)) :
    cornerTag21 Y ((degree (susp J) w+1)+1) (nativeSplitSumValue21 Z T w) =
      nativeBlockEval21 Z j T (normalizedBlockMk21 (k:=k) (⟨0,j⟩ : Sigma J)
        (rawCobSplitOperator21 k J (word w))) := by
  let u : Sigma J := ⟨0,j⟩
  let n := (degree (susp J) w+1)+1
  let t := cornerTag21 Y n
  let e := nativeBlockEval21 Z j T
  let q := normalizedBlockMk21 (k:=k) u
  let L : RawBlockAlgebra21 k J →ₗ[k] CornerTotal21 Y :=
    e.toLinearMap.comp q.toLinearMap
  let a := nativeSplitListValue21 Z T w
  let s : List (Sigma J) × List (Sigma J) → RawBlockAlgebra21 k J := fun p =>
    bareCobSplit21 k p.1 p.2
  have hs : rawCobSplitOperator21 k J (word w) = ((splits w).map s).sum :=
    rawCobSplitOperator_word21 (k:=k) w
  calc
    _ = t (((splits w).map a).sum) := rfl
    _ = ((splits w).map (t ∘ a)).sum := by rw [map_list_sum,List.map_map]
    _ = ((splits w).map (L ∘ s)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨l,r⟩ h
      have htag : t (nativeSignedSplitValue21 Z T h) = e (q (bareCobSplit21 k l r)) :=
        (nativeBlockEval_projectedSplit_tag21 Z j T l r (n:=n) (nativeSignedSplit_degree21 h)).symm
      exact (congrArg t (nativeSplitListValue_mem21 Z T h)).trans htag
    _ = L (((splits w).map s).sum) := by rw [map_list_sum,List.map_map]
    _ = _ := congrArg L hs.symm

#print axioms cornerTag_nativeSplitSumValue21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
