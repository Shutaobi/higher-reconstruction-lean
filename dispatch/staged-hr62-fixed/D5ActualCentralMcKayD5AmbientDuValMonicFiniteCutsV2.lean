import D5ActualCentralMcKayD5AmbientDuValMonicStep

/-! The original monic reduction unfolds into a literal finite
telescoping identity in Chart.Ring3, with the same H₀ factor each time. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open scoped BigOperators
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K

def originalD5AmbientDuValMonicIter (f : P) : ℕ → P :=
  Nat.rec f (fun _ a => originalD5AmbientDuValMonicStep K a)

def originalD5AmbientDuValRemainderCut (f : P) (N : ℕ) : P :=
  ∑ n ∈ Finset.range N, originalD5AmbientXLinearPart K (originalD5AmbientDuValMonicIter K f n)

def originalD5AmbientDuValQuotientCut (f : P) (N : ℕ) : P :=
  ∑ n ∈ Finset.range N, originalD5AmbientXShiftTwo K (originalD5AmbientDuValMonicIter K f n)

theorem originalD5AmbientDuValMonicIter_succ (f : P) (n : ℕ) :
    originalD5AmbientDuValMonicIter K f (n + 1) =
      originalD5AmbientDuValMonicStep K (originalD5AmbientDuValMonicIter K f n) := rfl

theorem originalD5AmbientDuValMonicCut_decomposition (f : P) (N : ℕ) :
    f = originalD5AmbientDuValRemainderCut K f N +
      originalD5DuValEquation K * originalD5AmbientDuValQuotientCut K f N +
      originalD5AmbientDuValMonicIter K f N := by
  induction N with
  | zero => simp [originalD5AmbientDuValRemainderCut, originalD5AmbientDuValQuotientCut,
      originalD5AmbientDuValMonicIter]
  | succ n ih =>
    let t := originalD5AmbientDuValMonicIter K f n
    have ht : t = originalD5AmbientXLinearPart K t +
        originalD5DuValEquation K * originalD5AmbientXShiftTwo K t +
        originalD5AmbientDuValMonicIter K f (n + 1) :=
      originalD5AmbientDuValMonicStep_equation K t
    calc
      f = originalD5AmbientDuValRemainderCut K f n +
          originalD5DuValEquation K * originalD5AmbientDuValQuotientCut K f n + t := ih
      _ = _ := by
        rw [ht]
        simp only [originalD5AmbientDuValRemainderCut, originalD5AmbientDuValQuotientCut,
          Finset.sum_range_succ]
        ring

#print axioms originalD5AmbientDuValMonicIter_succ
#print axioms originalD5AmbientDuValMonicCut_decomposition
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
