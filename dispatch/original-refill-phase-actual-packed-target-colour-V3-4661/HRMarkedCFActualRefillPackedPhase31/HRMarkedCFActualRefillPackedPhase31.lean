import HigherReconstruction.HRMarkedCFActualRefillPathTargetWords31
import HigherReconstruction.HRMarkedCFActualFinPrefixDegree31

/-! Read the existing dynamic signed Leibniz exponent as a literal
ordered word of (chosen inside position, true colour) pairs.
Only the actual degree component used by the Koszul sign is read. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open scoped BigOperators Classical
variable {I : Type}
set_option maxHeartbeats 1500000

def cfActualRefillIndexBody31 {n : ℕ} (d : Fin n → ℤ) (r : Option I) (j : Fin n) : Fin n → ℤ :=
  fun v => d v - if v=j then axisDegree r else 0

def cfActualRefillPackedPhase31 {n : ℕ} (d : Fin n → ℤ) : List (Fin n × Option I) → ℤ
  | [] => 0
  | (j,r)::l => axisDegree r * cfActualFinPrefixDegree31 d j +
      cfActualRefillPackedPhase31 (cfActualRefillIndexBody31 d r j) l

theorem cfActualRefillDegree_first31 {n : ℕ} (d : Fin n → Angle.Pair) (r : Option I) (j : Fin n) :
    (fun v => (cfActualRefillDegree31 r d j v).1) =
      cfActualRefillIndexBody31 (fun v => (d v).1) r j := by
  funext v
  by_cases h : v=j
  · simp only [cfActualRefillDegree31,cfActualRefillIndexBody31,if_pos h]
    change (d v).1+(flag r).shift.1 = (d v).1-axisDegree r
    cases r <;> simp [flag,Label.shift,axisDegree] <;> omega
  · simp only [cfActualRefillDegree31,cfActualRefillIndexBody31,if_neg h,sub_zero]

theorem cfActualRefillPrefixAt_total31 {n : ℕ} (d : Fin n → Angle.Pair) (r : Option I) (j : Fin n) :
    (∑ i, cfActualRefillPrefixAt31 r d j i) =
      axisDegree r * cfActualFinPrefixDegree31 (fun i => (d i).1) j := by
  rw [cfActualFinPrefixDegree31,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i<j <;> simp [cfActualRefillPrefixAt31,h]

theorem cfActualRefillPackedPhase_read31 {n : ℕ} (rs : List (Option I))
    (p : Fin rs.length → Fin n) (d : Fin n → Angle.Pair) :
    cfActualRefillPathExponent31 rs p d =
      cfActualRefillPackedPhase31 (fun i => (d i).1) (List.ofFn (fun j => (p j,rs.get j))) := by
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih =>
    let j := p (0 : Fin (rs.length+1))
    let t : List (Fin n × Option I) := List.ofFn (fun i : Fin rs.length => (p i.succ,rs.get i))
    have hw : List.ofFn (fun i : Fin (rs.length+1) => (p i,(r::rs).get i)) = (j,r)::t := by
      rw [List.ofFn_succ]
      rfl
    have hD := ih (fun i => p i.succ) (cfActualRefillDegree31 r d j)
    change (∑ i, cfActualRefillPrefixAt31 r d j i) +
        cfActualRefillPathExponent31 rs (fun i => p i.succ) (cfActualRefillDegree31 r d j) =
      cfActualRefillPackedPhase31 (fun i => (d i).1) (List.ofFn (fun i : Fin (rs.length+1) => (p i,(r::rs).get i)))
    rw [hw,cfActualRefillPackedPhase31,cfActualRefillPrefixAt_total31,hD,cfActualRefillDegree_first31]

#print axioms cfActualRefillDegree_first31
#print axioms cfActualRefillPrefixAt_total31
#print axioms cfActualRefillPackedPhase_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
