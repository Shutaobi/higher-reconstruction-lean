import HigherReconstruction.HRMarkedCFActualRefillPathSigned31

/-! The actual coefficient at each inside vertex is hit precisely by
its own ordered subsequence of the outside path. This identifies the
unsigned part of the genuine signed Leibniz branch with the ordinary
incoming actions on the literal chosen targets. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped BigOperators Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1500000

def cfActualRefillTargetColours31 :
    (rs : List (Option I)) → (Fin rs.length → Fin n) → Fin n → List (Option I)
  | [], _, _ => []
  | r::rs, p, i =>
      let tail := cfActualRefillTargetColours31 rs (fun j => p j.succ) i
      if i = p (0 : Fin (rs.length+1)) then r :: tail else tail

theorem cfActualUnsignedRefillPath_incoming31 (P : Palette k I)
    (rs : List (Option I)) (p : Fin rs.length → Fin n) (x : Fin n → Exterior k I) :
    cfActualUnsignedRefillPath31 P rs p x =
      (List.ofFn (fun i => Laurent.incoming P (x i)
        ((cfActualRefillTargetColours31 rs p i).map (fun r => (flag r).hit k)))).prod := by
  induction rs generalizing x with
  | nil => rfl
  | cons r rs ih =>
    rw [cfActualUnsignedRefillPath31,ih]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    by_cases h : i = p (0 : Fin (rs.length+1)) <;>
      simp [cfActualRefillUnsigned31,cfActualRefillTargetColours31,h,stepAt,Laurent.incoming]

#print axioms cfActualUnsignedRefillPath_incoming31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
