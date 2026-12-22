import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEval21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBoundaryCancel21

/-! The original projected one-block and signed split reads in the
actual finite-support target corner. This precedes both insertion
and split sums and does not assert a chain map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)} {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

theorem nativeBlockEval_projectedOneBlock_tag21 (w : List (Sigma J)) :
    nativeBlockEval21 Z j T (projectedCobOneBlock21 (k:=k) (⟨0,j⟩ : Sigma J) w) =
      cornerTag21 Y (degree (susp J) w+1) (blockValue21 Z T w) := by
  cases w with
  | nil =>
    have hz : projectedCobOneBlock21 (k:=k) (⟨0,j⟩ : Sigma J) [] = 0 := by
      rw [projectedCobOneBlock21,bareCobOneBlock21,dif_pos rfl,map_zero]
    rw [hz,map_zero,blockValue_empty21,map_zero]
  | cons a l =>
    let b : NonemptyBlock21 J := ⟨a::l,by simp⟩
    have hr : projectedCobOneBlock21 (k:=k) (⟨0,j⟩ : Sigma J) (a::l) =
        normalizedBlock21 (k:=k) (⟨0,j⟩ : Sigma J) b :=
      projectedCobOneBlock_nonempty21 (⟨0,j⟩ : Sigma J) (a::l) b.property
    exact (congrArg (nativeBlockEval21 Z j T) hr).trans (nativeBlockEval_onBlock21 Z j T b)

theorem nativeBlockEval_projectedSplit_tag21 (l r : List (Sigma J)) {n : ℤ}
    (h : (degree (susp J) l+1)+(degree (susp J) r+1)=n) :
    nativeBlockEval21 Z j T
        (normalizedBlockMk21 (k:=k) (⟨0,j⟩ : Sigma J) (bareCobSplit21 k l r)) =
      cornerTag21 Y n (koszulSign k (degree (susp J) l+1-1) •
        Y.m h (blockValue21 Z T l) (blockValue21 Z T r)) := by
  let u : Sigma J := ⟨0,j⟩
  let e := nativeBlockEval21 Z j T
  let a := projectedCobOneBlock21 (k:=k) u l
  let b := projectedCobOneBlock21 (k:=k) u r
  let s := koszulSign k (degree (susp J) l+1-1)
  let x := blockValue21 Z T l
  let y := blockValue21 Z T r
  calc
    _ = e (s • (a*b)) := congrArg e (projectedCobSplit_read21 (k:=k) u l r)
    _ = s • (e a*e b) := by rw [map_smul,map_mul]
    _ = s • (cornerTag21 Y (degree (susp J) l+1) x *
      cornerTag21 Y (degree (susp J) r+1) y) :=
      congrArg (fun z : CornerTotal21 Y => s • z) (congrArg₂
        (fun v w : CornerTotal21 Y => v*w)
          (nativeBlockEval_projectedOneBlock_tag21 Z j T l)
          (nativeBlockEval_projectedOneBlock_tag21 Z j T r))
    _ = s • cornerTag21 Y n (Y.m h x y) :=
      congrArg (fun z : CornerTotal21 Y => s • z) (cornerTag_mul21 Y h x y)
    _ = _ := (map_smul (cornerTag21 Y n) s (Y.m h x y)).symm

#print axioms nativeBlockEval_projectedOneBlock_tag21
#print axioms nativeBlockEval_projectedSplit_tag21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
