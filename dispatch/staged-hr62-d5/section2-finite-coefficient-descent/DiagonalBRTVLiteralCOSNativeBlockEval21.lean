import HigherReconstruction.DiagonalBRTVLiteralCOSBlockDecode21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedBlockRing21
import HigherReconstruction.DiagonalBRTVLiteralCOSCornerTotal21

/-! Actual algebra evaluation of the selected decoded target. This lands
in the finite-support total algebra of the same corner Y, not in a
formal algebra whose multiplicativity is a supplied premise. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

def blockTagValue21 (b : NonemptyBlock21 J) : CornerTotal21 Y :=
  cornerTag21 Y (degree (susp J) b.val + 1) (blockValue21 Z T b.val)

theorem blockTagValue_unit21 :
    blockTagValue21 Z j T (unitBlock21 (⟨0,j⟩ : Sigma J)) = 1 := by
  calc
    _ = cornerTag21 Y 0 (singletonBlockValue21 Z T 0 j) :=
      (cornerTag_cast21 Y (singletonBlockDegree21 0 j)
        (blockValue21 Z T [⟨0,j⟩])).symm
    _ = cornerTag21 Y 0 Y.u :=
      congrArg (fun x => cornerTag21 Y 0 x) (singletonBlockValue_unit21 Z j T)
    _ = 1 := cornerTag_unit21 Y

theorem blockTagValue_high21 (b : NonemptyBlock21 J)
    (hu : (⟨0,j⟩ : Sigma J) ∈ b.val) (hn : 2 ≤ b.val.length) :
    blockTagValue21 Z j T b = 0 :=
  (congrArg (fun x => cornerTag21 Y (degree (susp J) b.val + 1) x)
    (blockValue_high21 Z T b.val hu hn)).trans (map_zero _)

def nativeBlockEval21 : NormalizedBlockAlgebra21 k (⟨0,j⟩ : Sigma J) →ₐ[k] CornerTotal21 Y :=
  normalizedBlockEval21 (⟨0,j⟩ : Sigma J) (blockTagValue21 Z j T)
    (blockTagValue_unit21 Z j T) (blockTagValue_high21 Z j T)

theorem nativeBlockEval_onBlock21 (b : NonemptyBlock21 J) :
    nativeBlockEval21 Z j T (normalizedBlock21 (⟨0,j⟩ : Sigma J) b) =
      blockTagValue21 Z j T b :=
  normalizedBlockEval_onBlock21 _ _ _ _ b

theorem nativeBlockEval_onList21 (bs : List (NonemptyBlock21 J)) :
    nativeBlockEval21 Z j T ((bs.map (normalizedBlock21 (k:=k) (⟨0,j⟩ : Sigma J))).prod) =
      (bs.map (blockTagValue21 Z j T)).prod := by
  induction bs with
  | nil => exact map_one (nativeBlockEval21 Z j T)
  | cons b bs ih =>
    simp only [List.map_cons,List.prod_cons,map_mul,nativeBlockEval_onBlock21,ih]

theorem nativeBlockEval_onSingleton21 (n : ℤ) (i : J n) :
    nativeBlockEval21 Z j T (normalizedBlock21 (⟨0,j⟩ : Sigma J) ⟨[⟨n,i⟩],by simp⟩) =
      cornerTag21 Y n (singletonBlockValue21 Z T n i) := by
  rw [nativeBlockEval_onBlock21]
  exact (cornerTag_cast21 Y (singletonBlockDegree21 n i)
    (blockValue21 Z T [⟨n,i⟩])).symm

#print axioms blockTagValue_unit21
#print axioms blockTagValue_high21
#print axioms nativeBlockEval21
#print axioms nativeBlockEval_onList21
#print axioms nativeBlockEval_onSingleton21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
