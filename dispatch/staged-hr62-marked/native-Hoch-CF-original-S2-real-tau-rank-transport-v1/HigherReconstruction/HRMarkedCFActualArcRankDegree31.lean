import HigherReconstruction.HRMarkedCFActualRankInversionPrefix31
import HigherReconstruction.HRMarkedCFActualArcPrefixDebit31

/-! The two degree debits in the real τ are precisely the impulses
at its actual target and actual source. The rank-crossing formula at
the original address recovers the already verified literal phase. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open OrderingSign
open scoped BigOperators Classical
variable {I : Type} [DecidableEq I] {b m : ℕ}

theorem cfActualArcTotalTargetDebit31 (a : Arc b m) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    total s (cfActualArcBody31 a r d) =
      cfActualRankDebit31 (total s d) a.2 (axisDegree r) := by
  funext v
  by_cases h : v=a.2
  · have ht := h.symm
    simp only [total,cfActualArcBody31,cfActualRankDebit31,if_pos h,if_pos ht]
    ring
  · have ht := Ne.symm h
    simp only [total,cfActualArcBody31,cfActualRankDebit31,if_neg h,if_neg ht,sub_zero]

theorem cfActualArcTotalSourceDebit31 (a : Arc b m) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (live : 0<s (a.1,r)) :
    total (remaining s (a.1,r)) (cfActualArcBody31 a r d) =
      cfActualRankDebit31 (total s (cfActualArcBody31 a r d)) (.inl a.1) (1-axisDegree r) := by
  funext v
  simp only [total,cfActualRankDebit31,cfActualArcDuals_spend31 a r s live]
  by_cases h : v=(.inl a.1 : Vertex b m)
  · have he := h.symm
    simp only [if_pos h,if_pos he]
    ring
  · have he := Ne.symm h
    simp only [if_neg h,if_neg he,sub_zero]

theorem cfActualArcRankPrefix_default31 (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (v : Vertex b m) :
    cfActualRankPrefix31 address (total s d) v = prefixDegree s d v := by
  unfold cfActualRankPrefix31 prefixDegree total cfActualRankPrefixBit31
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

def cfActualArcRankCrossSign31 (rank : Vertex b m → ℕ) (a : Arc b m) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) : ℤ :=
  axisDegree r + (-axisDegree r)*cfActualRankPrefix31 rank (total s d) a.2 +
    (-(1-axisDegree r)) * (cfActualRankPrefix31 rank (total s (cfActualArcBody31 a r d)) (.inl a.1) +
      cfActualArcBody31 a r d (.inl a.1))

theorem cfActualArcRankCross_default31 (a : Arc b m) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) :
    cfActualArcRankCrossSign31 address a r s d = cfActualArcCrossSign31 a r s d := by
  simp only [cfActualArcRankCrossSign31,cfActualArcCrossSign31,cfActualArcRankPrefix_default31]

#print axioms cfActualArcTotalTargetDebit31
#print axioms cfActualArcTotalSourceDebit31
#print axioms cfActualArcRankPrefix_default31
#print axioms cfActualArcRankCross_default31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
