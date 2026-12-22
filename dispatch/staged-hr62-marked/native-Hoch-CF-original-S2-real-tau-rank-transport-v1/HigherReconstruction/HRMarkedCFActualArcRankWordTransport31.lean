import HigherReconstruction.HRMarkedCFActualArcRankCrossTransport31
import HigherReconstruction.HRMarkedCFActualArcStockWord31

/-! Move the whole actual live parent τ word to a new vertex order.
The fixed phase at each real prefix telescopes to the correct input
and output reordering. The zero branch is not made artificially live. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open OrderingSign
open scoped Classical
variable {I : Type} [DecidableEq I] {b m : ℕ}
set_option maxHeartbeats 1450000

def cfActualArcRankWordPhase31 (rank : Vertex b m → ℕ)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) : List (CFActualColouredArc31 b m I) → ℤ
  | [] => 0
  | a::l => cfActualArcRankCrossSign31 rank a.1 a.2 s d +
      cfActualArcRankWordPhase31 rank (remaining s (a.1.1,a.2)) (cfActualArcBody31 a.1 a.2 d) l

theorem cfActualArcRankWord_default31 (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (l : List (CFActualColouredArc31 b m I)) :
    cfActualArcRankWordPhase31 address s d l = cfActualArcWordExponent31 s d l := by
  induction l generalizing s d with
  | nil => rfl
  | cons a l ih =>
    rw [cfActualArcRankWordPhase31,cfActualArcWordExponent31,cfActualArcRankCross_default31,ih]

theorem cfActualArcRankWordTransport31 [Fintype I] (A B : Vertex b m → ℕ)
    (hA : Function.Injective A) (hB : Function.Injective B)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (l : List (CFActualColouredArc31 b m I))
    (live : consume s (cfActualArcSites31 l) ≠ 0) :
    let D := total s d
    let D' := total (cfActualArcStockAfter31 s l) (cfActualArcBodyAfter31 d l)
    ∃ n : ℤ, cfActualArcRankWordPhase31 A s d l +
        cfActualRankInvBilinear31 A B D D - cfActualRankInvBilinear31 A B D' D' =
          cfActualArcRankWordPhase31 B s d l + 2*n := by
  induction l generalizing s d with
  | nil =>
    use 0
    simp only [cfActualArcRankWordPhase31,cfActualArcStockAfter31,cfActualArcBodyAfter31,
      zero_add,sub_self,mul_zero]
  | cons a l ih =>
    let p : Axis b I := (a.1.1,a.2)
    let s' := remaining s p
    let d' := cfActualArcBody31 a.1 a.2 d
    have hpos : 0<s p := by
      by_contra hn
      have hzero := Nat.eq_zero_of_not_pos hn
      apply live
      change s p * consume s' (cfActualArcSites31 l) = 0
      rw [hzero,Nat.zero_mul]
    have hTail : consume s' (cfActualArcSites31 l) ≠ 0 := by
      intro hzero
      apply live
      change s p * consume s' (cfActualArcSites31 l) = 0
      rw [hzero,Nat.mul_zero]
    obtain ⟨n,he⟩ := cfActualArcRankCrossTransport31 A B hA hB a.1 a.2 s d hpos
    obtain ⟨j,hj⟩ := ih s' d' hTail
    use n+j
    simp only [cfActualArcRankWordPhase31,cfActualArcStockAfter31,cfActualArcBodyAfter31]
    dsimp only [p,s',d'] at hj
    dsimp only at he
    linear_combination he+hj

#print axioms cfActualArcRankWord_default31
#print axioms cfActualArcRankWordTransport31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
