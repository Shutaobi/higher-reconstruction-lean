import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarThreeCutSigns21

/-! The two one-cut rows and the all-cut row on the actual ordered
three-letter word, before any lower terms are discarded. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobDifferential_threeLeftCut21 (st : StrictMinimal (susp J) u m) (a b c : Sigma J) :
    normalizedCobDifferential21 u st (normalizedCobThreeLeftCut21 k u a b c) =
      koszulSign k (susp J a+1) •
        (projectedCobOneBlock21 (k:=k) u [a] * normalizedCobEtaLinear21 k u (m [b,c])) -
      koszulSign k (susp J a+susp J b+1) • normalizedCobThreeBothCuts21 k u a b c := by
  let A := projectedCobOneBlock21 (k:=k) u [a]
  let B := projectedCobOneBlock21 (k:=k) u [b]
  let C := projectedCobOneBlock21 (k:=k) u [c]
  let E := normalizedCobEtaLinear21 k u (m [b,c])
  let R := koszulSign k (susp J a+1) • (A*E)
  let Z := normalizedCobThreeBothCuts21 k u a b c
  calc
    _ = koszulSign k (susp J a+1) • (A*(E+koszulSign k (susp J b+1) • (B*C))) := by
      unfold normalizedCobThreeLeftCut21
      rw [normalizedCobDifferential_leibniz21,normalizedCobDifferential_singleValue21,zero_mul,zero_add,
        normalizedCobParity_singleValue21,normalizedCobDifferential_twoLetter21,smul_mul_assoc]
    _ = R + (koszulSign k (susp J a+1)*koszulSign k (susp J b+1)) • Z := by
      rw [mul_add,smul_add,Algebra.mul_smul_comm,smul_smul]
      dsimp only [R, Z, normalizedCobThreeBothCuts21, A, B, C]
    _ = R + (-koszulSign k (susp J a+susp J b+1)) • Z :=
      congrArg (fun e : k => R+e • Z) (normalizedCobThreeCutSigns21 a b)
    _ = _ := (congrArg (fun z : NormalizedBlockAlgebra21 k u => R+z)
      (neg_smul (koszulSign k (susp J a+susp J b+1)) Z)).trans (sub_eq_add_neg _ _).symm

theorem normalizedCobDifferential_threeRightCut21 (st : StrictMinimal (susp J) u m) (a b c : Sigma J) :
    normalizedCobDifferential21 u st (normalizedCobThreeRightCut21 k u a b c) =
      normalizedCobEtaLinear21 k u (m [a,b]) * projectedCobOneBlock21 (k:=k) u [c] +
        koszulSign k (susp J a+1) • normalizedCobThreeBothCuts21 k u a b c := by
  unfold normalizedCobThreeRightCut21 normalizedCobThreeBothCuts21
  rw [normalizedCobDifferential_leibniz21,normalizedCobDifferential_singleValue21,mul_zero,add_zero,
    normalizedCobDifferential_twoLetter21,add_mul,smul_mul_assoc,mul_assoc]

theorem normalizedCobDifferential_threeBothCuts21 (st : StrictMinimal (susp J) u m) (a b c : Sigma J) :
    normalizedCobDifferential21 u st (normalizedCobThreeBothCuts21 k u a b c) = 0 := by
  unfold normalizedCobThreeBothCuts21
  rw [normalizedCobDifferential_leibniz21,normalizedCobDifferential_singleValue21,
    normalizedCobDifferential_cleanPairCut21,zero_mul,mul_zero,zero_add]

#print axioms normalizedCobDifferential_threeLeftCut21
#print axioms normalizedCobDifferential_threeRightCut21
#print axioms normalizedCobDifferential_threeBothCuts21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
