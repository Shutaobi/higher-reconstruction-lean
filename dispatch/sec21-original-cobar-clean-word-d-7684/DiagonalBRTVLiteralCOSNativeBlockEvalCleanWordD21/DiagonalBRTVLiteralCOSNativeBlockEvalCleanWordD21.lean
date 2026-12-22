import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalGeneratorD21
import HigherReconstruction.DiagonalBRTVLiteralCOSCornerTotalDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalPiece21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarPureWordLeibnizRead21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordDifferentialDegree21

/-! The same evaluator commutes with d on every finite clean word.
The cons step uses the original homogeneous head, the original tagged
tail read, and the two canonical source and target Leibniz identities.
It does not yet extend the identity linearly to the entire quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

theorem nativeBlockEval_cleanWord_d21
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m)
    (bs : List (CleanBlock21 (⟨0,j⟩ : Sigma J))) :
    nativeBlockEval21 Z j T
      (normalizedCobDifferential21 (⟨0,j⟩ : Sigma J) st
        (normalizedCobCleanWord21 k (⟨0,j⟩ : Sigma J) bs)) =
      cornerTotalDifferential21 Y
        (nativeBlockEval21 Z j T (normalizedCobCleanWord21 k (⟨0,j⟩ : Sigma J) bs)) := by
  let u : Sigma J := ⟨0,j⟩
  let E := nativeBlockEval21 Z j T
  let d := normalizedCobDifferential21 u st
  let D := cornerTotalDifferential21 Y
  change E (d (normalizedCobCleanWord21 k u bs)) = D (E (normalizedCobCleanWord21 k u bs))
  induction bs with
  | nil =>
    change E (d 1) = D (E 1)
    have hD : D (1 : CornerTotal21 Y) = 0 := by
      calc
        _ = D (cornerTag21 Y 0 Y.u) := congrArg D (cornerTag_unit21 Y).symm
        _ = cornerTag21 Y (0+1) (Y.c.d 0 Y.u) := cornerTotalDifferential_tag21 Y 0 Y.u
        _ = cornerTag21 Y (0+1) 0 := congrArg (cornerTag21 Y (0+1)) Y.du
        _ = 0 := map_zero (cornerTag21 Y (0+1))
    calc
      _ = E 0 := congrArg E (normalizedCobDifferential_atOne21 u st)
      _ = 0 := map_zero E
      _ = D (1 : CornerTotal21 Y) := hD.symm
      _ = _ := congrArg D (map_one E).symm
  | cons b bs ih =>
    let a := normalizedBlock21 (k:=k) u b.val
    let x := normalizedCobCleanWord21 k u bs
    let p := normalizedCobCleanBlockDegree21 b
    let q := degree normalizedCobCleanBlockDegree21 bs
    let v := blockValue21 Z T b.val.val
    let xq : (normalizedCobDGA21 u st).c.X q :=
      ⟨x,normalizedCobIntegralPiece_word21 (k:=k) u bs⟩
    let w := nativeBlockEvalPiece21 Z j T st q xq
    have hproj : projectedCobOneBlock21 (k:=k) u b.val.val = a :=
      projectedCobOneBlock_nonempty21 u b.val.val b.val.property
    have ha : E a = cornerTag21 Y p v :=
      (congrArg E hproj.symm).trans (nativeBlockEval_projectedOneBlock_tag21 Z j T b.val.val)
    have hda : E (d a) = cornerTag21 Y (p+1) (Y.c.d p v) :=
      (congrArg (fun z : NormalizedBlockAlgebra21 k u => E (d z)) hproj.symm).trans
        (nativeBlockEval_projectedOneBlock_dtag21 Z j T st b.val.val)
    have hxread : normalizedCobDGARead21 u st q xq = x := rfl
    have hx : cornerTag21 Y q w = E x :=
      (nativeBlockEvalPiece_tag21 Z j T st q xq).trans (congrArg E hxread)
    have hdx : E (d x) = cornerTag21 Y (q+1) (Y.c.d q w) :=
      ih.trans ((congrArg D hx.symm).trans (cornerTotalDifferential_tag21 Y q w))
    change E (d (a*x)) = D (E (a*x))
    calc
      _ = E (d a*x + DiagonalWeights.twist p (a*d x)) :=
        congrArg E (normalizedCobDifferential_cleanCons21 u st b bs)
      _ = E (d a)*E x + DiagonalWeights.twist p (E a*E (d x)) := by
        simp only [map_add,map_mul,DiagonalWeights.twist_map]
      _ = cornerTag21 Y (p+1) (Y.c.d p v) * cornerTag21 Y q w +
          DiagonalWeights.twist p (cornerTag21 Y p v * cornerTag21 Y (q+1) (Y.c.d q w)) :=
        congrArg₂ (fun l r : CornerTotal21 Y => l+DiagonalWeights.twist p r)
          (congrArg₂ (fun l r : CornerTotal21 Y => l*r) hda hx.symm)
          (congrArg₂ (fun l r : CornerTotal21 Y => l*r) ha hdx)
      _ = D (cornerTag21 Y p v * cornerTag21 Y q w) :=
        (cornerTotalDifferential_tag_mul21 Y (rfl : p+q=p+q) v w).symm
      _ = _ := congrArg D
        ((congrArg₂ (fun l r : CornerTotal21 Y => l*r) ha.symm hx).trans (map_mul E a x).symm)

#print axioms nativeBlockEval_cleanWord_d21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
