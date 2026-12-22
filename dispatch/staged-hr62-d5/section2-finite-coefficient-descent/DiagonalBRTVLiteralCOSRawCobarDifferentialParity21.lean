import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarSplitParity21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceInsertionWeight21

/-! The actual raw differential is odd on each nonempty block.
The suspended insertion uses its original homogeneous support; each
original signed split already has the same shifted parity. No square
law or stability of the unit quotient is used here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}

theorem rawCobParity_bareOneBlockLinear21 (n : ℤ) {x : Words k (Sigma J)}
    (hx : x ∈ BarTriangular.Homogeneous k (susp J) n) :
    rawCobParity21 k J (bareCobOneBlockLinear21 k x) =
      koszulSign k (n+1) • bareCobOneBlockLinear21 k x := by
  let I : Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J := bareCobOneBlockLinear21 k
  let L : Words k (Sigma J) →ₗ[k] RawBlockAlgebra21 k J :=
    (rawCobParity21 k J).toLinearMap.comp I - koszulSign k (n+1) • I
  have hz : L x = 0 := by
    refine BarVariation.linear_kill L (P := fun w => degree (susp J) w = n) ?_ hx
    intro w hw
    change rawCobParity21 k J (bareCobOneBlockLinear21 k (word w)) -
      koszulSign k (n+1) • bareCobOneBlockLinear21 k (word w) = 0
    rw [bareCobOneBlockLinear_word21,rawCobParity_bareOneBlock21,hw,sub_self]
  exact sub_eq_zero.mp hz

private theorem rawCobParity_splitSum21 (w : List (Sigma J)) :
    rawCobParity21 k J (((splits w).map fun p => bareCobSplit21 k p.1 p.2).sum) =
      koszulSign k (degree (susp J) w + 1 + 1) •
        (((splits w).map fun p => bareCobSplit21 k p.1 p.2).sum) := by
  let S : List (Sigma J) × List (Sigma J) → RawBlockAlgebra21 k J :=
    fun p => bareCobSplit21 k p.1 p.2
  let c := koszulSign k (degree (susp J) w + 1 + 1)
  have each : ∀ p ∈ splits w, rawCobParity21 k J (S p) = c • S p := by
    rintro ⟨l,r⟩ h
    exact rawCobParity_split21 w l r h
  change rawCobParity21 k J (((splits w).map S).sum) = c • (((splits w).map S).sum)
  generalize splits w = sites at each ⊢
  induction sites with
  | nil => simp only [List.map_nil,List.sum_nil,map_zero,smul_zero]
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,map_add,smul_add]
    exact congrArg₂ (· + ·) (each p List.mem_cons_self)
      (ih fun q hq => each q (List.mem_cons_of_mem _ hq))

theorem rawCobParity_blockDifferential21 {m : Ops k (Sigma J)}
    (hm : ContactDescent.Small.Minimal (susp J) m) (w : List (Sigma J)) :
    rawCobParity21 k J (bareCobBlockDifferential21 m w) =
      koszulSign k (degree (susp J) w + 1 + 1) • bareCobBlockDifferential21 m w := by
  have hI := rawCobParity_bareOneBlockLinear21 (degree (susp J) w + 1)
    (cosOriginalInsertion_grade21 hm w)
  simp only [bareCobBlockDifferential21,map_sub,hI,rawCobParity_splitSum21,smul_sub]

theorem rawCobParity_anticommuteBlock21 {m : Ops k (Sigma J)}
    (hm : ContactDescent.Small.Minimal (susp J) m) (b : NonemptyBlock21 J) :
    rawCobParity21 k J (rawCobDifferential21 m (bareBlock21 k b)) =
      -rawCobDifferential21 m (rawCobParity21 k J (bareBlock21 k b)) := by
  rw [rawCobDifferential_block21,rawCobParity_block21,map_smul,
    rawCobDifferential_block21,rawCobParity_blockDifferential21 hm,
    ← BarDesuspension.neg_sign (k:=k) (degree (susp J) b.val + 1),neg_smul]

#print axioms rawCobParity_bareOneBlockLinear21
#print axioms rawCobParity_blockDifferential21
#print axioms rawCobParity_anticommuteBlock21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
