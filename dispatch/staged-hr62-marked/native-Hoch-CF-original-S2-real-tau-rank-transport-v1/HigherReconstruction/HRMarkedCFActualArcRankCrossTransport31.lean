import HigherReconstruction.HRMarkedCFActualArcRankDegree31

/-! Transport the real single arrow from one vertex order to another:
its phase difference is exactly the change of the Koszul
reordering between its actual input and output grading, modulo 2. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open OrderingSign
open scoped Classical
variable {I : Type} [DecidableEq I] {b m : ℕ}
set_option maxHeartbeats 1350000

theorem cfActualArcRankCrossTransport31 (A B : Vertex b m → ℕ)
    (hA : Function.Injective A) (hB : Function.Injective B) (a : Arc b m) (r : Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (live : 0<s (a.1,r)) :
    let D := total s d
    let D' := total (remaining s (a.1,r)) (cfActualArcBody31 a r d)
    ∃ n : ℤ, cfActualArcRankCrossSign31 A a r s d +
        cfActualRankInvBilinear31 A B D D - cfActualRankInvBilinear31 A B D' D' =
          cfActualArcRankCrossSign31 B a r s d + 2*n := by
  dsimp only
  let D := total s d
  let T := total s (cfActualArcBody31 a r d)
  let v : Vertex b m := .inl a.1
  let p := axisDegree r
  let q := 1-p
  have hT := cfActualRankInvPrefixDebit31 A B hA hB D a.2 p
  have hS := cfActualRankInvPrefixDebit31 A B hA hB T v q
  have Ht : T = cfActualRankDebit31 D a.2 p := cfActualArcTotalTargetDebit31 a r s d
  have Hs : total (remaining s (a.1,r)) (cfActualArcBody31 a r d) =
      cfActualRankDebit31 T v q := cfActualArcTotalSourceDebit31 a r s d live
  rw [← Ht] at hT
  rw [← Hs] at hS
  use p*(cfActualRankPrefix31 B D a.2-cfActualRankPrefixOverlap31 A B D a.2) +
    q*(cfActualRankPrefix31 B T v-cfActualRankPrefixOverlap31 A B T v)
  simp only [cfActualArcRankCrossSign31]
  dsimp only [D,T,p,q,v] at hT hS ⊢
  linear_combination hT+hS

#print axioms cfActualArcRankCrossTransport31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
