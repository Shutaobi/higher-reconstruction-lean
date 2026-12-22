import HigherReconstruction.DiagonalBRTVSYStalkGenericFaceFirst
import HigherReconstruction.DiagonalBRTVSYStalkGenericFaceMerge
import HigherReconstruction.DiagonalBRTVSYStalkGenericFaceBack

/-!
# All pairs of the actual unnormalized stalk faces

For each lower-triangular pair, the shifted transposed pair has
the same value. The argument uses only the actual first face,
actual recursive merges, and actual terminal source action.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFaceCore

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (M : Coh R) {N : Coh R}

theorem pair_law (n t : ℕ) (F : WordFun k M N n t)
    (i : Fin (n + 2)) (j : Fin (n + 3)) (h : j.val ≤ i.val)
    (w : Fin (n + 2) → R) (x : stage k M 0) :
    face k M (n + 1) t (face k M n t F i) j w x =
      face k M (n + 1) t (face k M n t F (j.castLT (lt_of_le_of_lt h i.isLt))) i.succ w x := by
  cases j using Fin.cases with
  | zero =>
      have hc : (0 : Fin (n + 3)).castLT (lt_of_le_of_lt h i.isLt) = (0 : Fin (n + 2)) := rfl
      rw [hc]
      exact (first_law k M n t F i w x).symm
  | succ j =>
      cases j using Fin.lastCases with
      | last => exact ((not_lt_of_ge h) i.isLt).elim
      | cast j =>
          cases i using Fin.cases with
          | zero => exact (Nat.not_succ_le_zero _ h).elim
          | succ i =>
              cases i using Fin.lastCases with
              | last =>
                  cases j using Fin.lastCases with
                  | last =>
                      have hc : ((Fin.last n).castSucc.succ : Fin (n + 3)).castLT
                          (lt_of_le_of_lt h (Fin.last n).succ.isLt) = (Fin.last n).succ := rfl
                      rw [hc]
                      change face k M (n + 1) t (face k M n t F (Fin.last n).succ)
                          (Fin.last n).castSucc.succ w x =
                        face k M (n + 1) t (face k M n t F (Fin.last n).succ)
                          (Fin.last (n + 1)).succ w x
                      simpa only [face_adjacent, face_back] using adjacent_last_back k M n t F w x
                  | cast j =>
                      have hc : (j.castSucc.castSucc.succ : Fin (n + 3)).castLT
                          (lt_of_le_of_lt h (Fin.last n).succ.isLt) = j.castSucc.succ := rfl
                      rw [hc]
                      change face k M (n + 1) t (face k M n t F (Fin.last n).succ)
                          j.castSucc.castSucc.succ w x =
                        face k M (n + 1) t (face k M n t F j.castSucc.succ)
                          (Fin.last (n + 1)).succ w x
                      simpa only [face_adjacent, face_back] using adjacent_back k M n t F j w x
              | cast i =>
                  have h' : j.val ≤ i.val := Nat.le_of_succ_le_succ h
                  let j' : Fin n := j.castLT (lt_of_le_of_lt h' i.isLt)
                  have hc : (j.castSucc.succ : Fin (n + 3)).castLT
                      (lt_of_le_of_lt h i.castSucc.succ.isLt) = j'.castSucc.succ := rfl
                  rw [hc]
                  change face k M (n + 1) t (face k M n t F i.castSucc.succ)
                      j.castSucc.succ w x =
                    face k M (n + 1) t (face k M n t F j'.castSucc.succ)
                      i.succ.castSucc.succ w x
                  simpa only [face_adjacent, adjacent] using
                    congrArg (fun u => F u x) (GenericRaw.merge_merge n i j h' w)

#print axioms pair_law

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFaceCore
end
