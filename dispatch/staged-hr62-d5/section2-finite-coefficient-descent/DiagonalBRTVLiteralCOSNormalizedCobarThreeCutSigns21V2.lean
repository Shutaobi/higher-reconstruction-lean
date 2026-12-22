import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarFirstSeparatorPair21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarIntegralParity21

/-! The two one-cut rows and the all-cut row on the actual ordered
three-letter word, before any lower terms are discarded. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

def normalizedCobThreeLeftCut21 (k : Type) [Field k] (u a b c : Sigma J) :
    NormalizedBlockAlgebra21 k u :=
  projectedCobOneBlock21 (k:=k) u [a] * projectedCobOneBlock21 (k:=k) u [b,c]

def normalizedCobThreeRightCut21 (k : Type) [Field k] (u a b c : Sigma J) :
    NormalizedBlockAlgebra21 k u :=
  projectedCobOneBlock21 (k:=k) u [a,b] * projectedCobOneBlock21 (k:=k) u [c]

def normalizedCobThreeBothCuts21 (k : Type) [Field k] (u a b c : Sigma J) :
    NormalizedBlockAlgebra21 k u :=
  projectedCobOneBlock21 (k:=k) u [a] *
    (projectedCobOneBlock21 (k:=k) u [b] * projectedCobOneBlock21 (k:=k) u [c])

theorem normalizedCobDifferential_singleValue21 (st : StrictMinimal (susp J) u m) (a : Sigma J) :
    normalizedCobDifferential21 u st (projectedCobOneBlock21 (k:=k) u [a]) = 0 := by
  have h : normalizedCobDifferential21 u st
      (normalizedCobEtaLinear21 k u (Finsupp.single a (1:k))) = 0 :=
    LinearMap.congr_fun (normalizedCobEtaLinear_closed21 u st) (Finsupp.single a (1:k))
  rw [normalizedCobEtaLinear_single21,one_smul] at h
  exact h

theorem normalizedCobParity_singleValue21 (st : StrictMinimal (susp J) u m) (a : Sigma J) :
    normalizedCobParity21 u st (projectedCobOneBlock21 (k:=k) u [a]) =
      koszulSign k (susp J a+1) • projectedCobOneBlock21 (k:=k) u [a] := by
  have h : projectedCobOneBlock21 (k:=k) u [a] ∈ normalizedCobIntegralPiece21 k u (susp J a+1) := by
    simpa [degree] using projectedCobOneBlock_integral21 u st [a]
  exact normalizedCobParity_integral21 u st h

theorem normalizedCobThreeCutSigns21 (a b : Sigma J) :
    koszulSign k (susp J a+1) * koszulSign k (susp J b+1) =
      -koszulSign k (susp J a+susp J b+1) := by
  calc
    _ = koszulSign k ((susp J a+1)+(susp J b+1)) :=
      (koszulSign_add (k:=k) (susp J a+1) (susp J b+1)).symm
    _ = koszulSign k (susp J a+susp J b+1+1) := congrArg (koszulSign k) (by omega)
    _ = _ := (BarDesuspension.neg_sign (susp J a+susp J b+1)).symm

#print axioms normalizedCobDifferential_singleValue21
#print axioms normalizedCobParity_singleValue21
#print axioms normalizedCobThreeCutSigns21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
