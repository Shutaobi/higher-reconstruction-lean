import HigherReconstruction.HRMarkedCFAffineDomain31
import HigherReconstruction.HRMarkedCFAffineRows31

/-! The exact inverse to the moving affine derivative on the original
Conf⁺ frame. Translation and dilation are the actual first aerial's
two raw directions. The remaining tangent is in the same fixed-i
chart that appears in the printed row formula. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {b m : ℕ}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

structure CFOriginalRawVelocity31 (K : Type z) (b m : ℕ) where
  air : Fin (b+1) → K × K
  ground : Fin m → K

def cfNormalizeRawVelocity31 (U : CFConfPlus31 K b m) (v : CFOriginalRawVelocity31 K b m) : Chart K b m
  | .inl (i,false) =>
    ((v.air i.succ).1 - (v.air 0).1 - (v.air 0).2*(aerial (cfNormalizeAffineRaw31 U) i.succ).1) / (U.air 0).2
  | .inl (i,true) =>
    ((v.air i.succ).2 - (v.air 0).2*(aerial (cfNormalizeAffineRaw31 U) i.succ).2) / (U.air 0).2
  | .inr j =>
    (v.ground j - (v.air 0).1 - (v.air 0).2*(cfNormalizeAffineRaw31 U (.inr j))) / (U.air 0).2

omit [LinearOrder K] in
theorem cfAffineVelocity_restoreCoord31 (a d s c w : K) (hs : s ≠ 0) :
    a+d*c+s*((w-a-d*c)/s) = w := by
  rw [mul_comm s,div_mul_cancel₀ _ hs]
  ring

theorem cfOriginalRawVelocity_air31 (U : CFConfPlus31 K b m) (v : CFOriginalRawVelocity31 K b m)
    (i : Fin (b+1)) :
    cfAffineVelocity31 (v.air 0).1 (v.air 0).2 (U.air 0).2
      (aerial (cfNormalizeAffineRaw31 U) i) (speed (cfNormalizeRawVelocity31 U v) i) = v.air i := by
  cases i using Fin.cases with
  | zero => apply Prod.ext <;> simp [cfAffineVelocity31,aerial,speed]
  | succ i =>
    apply Prod.ext
    · exact cfAffineVelocity_restoreCoord31 _ _ _ _ _ (ne_of_gt (U.positive 0))
    · simpa only [zero_add,sub_zero] using
        (cfAffineVelocity_restoreCoord31 (0:K) (v.air 0).2 (U.air 0).2
          (aerial (cfNormalizeAffineRaw31 U) i.succ).2 (v.air i.succ).2 (ne_of_gt (U.positive 0)))

theorem cfOriginalRawVelocity_ground31 (U : CFConfPlus31 K b m) (v : CFOriginalRawVelocity31 K b m)
    (j : Fin m) :
    cfAffineVelocity31 (v.air 0).1 (v.air 0).2 (U.air 0).2
      (point (cfNormalizeAffineRaw31 U) (.inr j)) (tangent (cfNormalizeRawVelocity31 U v) (.inr j)) =
        (v.ground j,0) := by
  apply Prod.ext
  · exact cfAffineVelocity_restoreCoord31 _ _ _ _ _ (ne_of_gt (U.positive 0))
  · change (v.air 0).2*0 + (U.air 0).2*0 = 0
    simp

#print axioms cfOriginalRawVelocity_air31
#print axioms cfOriginalRawVelocity_ground31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
