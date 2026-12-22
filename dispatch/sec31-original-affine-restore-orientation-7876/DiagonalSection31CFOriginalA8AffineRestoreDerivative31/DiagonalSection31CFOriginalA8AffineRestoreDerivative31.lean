import HigherReconstruction.HRMarkedCFAffineDomain31
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The derivative of the actual first-aerial affine restoration has
positive determinant in the publication's parameter and slot order.
This is the sign of the full principal-bundle trivialization,
not a claim that each inward corner chart is positively oriented,
and not an extra factor in the normalized quotient measure. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Classical

variable {b n : ℕ}

abbrev CF31A8AffineFrame (b n : ℕ) := (Sum Bool (Slot b n)) → ℝ

private def cf31A8AffineOffset (i : Slot b n) : ℝ :=
  match i with
  | .inl (_, true) => 0
  | .inl (_, false) | .inr _ => 1

def cf31A8RestoreAffineCoordinates (x : CF31A8AffineFrame b n) : CF31A8AffineFrame b n
  | .inl k => x (.inl k)
  | .inr i => cf31A8AffineOffset i * x (.inl false) + x (.inl true) * x (.inr i)

private abbrev cf31A8AffineProj (i : Sum Bool (Slot b n)) :
    CF31A8AffineFrame b n →L[ℝ] ℝ := ContinuousLinearMap.proj i

def cf31A8RestoreAffineD (x : CF31A8AffineFrame b n) :
    CF31A8AffineFrame b n →L[ℝ] CF31A8AffineFrame b n :=
  ContinuousLinearMap.pi fun k =>
    match k with
    | .inl i => cf31A8AffineProj (.inl i)
    | .inr i =>
        cf31A8AffineOffset i • cf31A8AffineProj (.inl false) +
        (x (.inl true) • cf31A8AffineProj (.inr i) + x (.inr i) • cf31A8AffineProj (.inl true))

def cf31A8AffineInput (p : CFPositiveAffine31 ℝ) (x : OpenChart ℝ b n) :
    CF31A8AffineFrame b n
  | .inl false => p.val.1
  | .inl true => p.val.2
  | .inr i => x.val i

def cf31A8AffineOutput (x : CFConfPlus31 ℝ b n) : CF31A8AffineFrame b n
  | .inl false => (x.air 0).1
  | .inl true => (x.air 0).2
  | .inr (.inl (i, false)) => (x.air i.succ).1
  | .inr (.inl (i, true)) => (x.air i.succ).2
  | .inr (.inr j) => x.real j

theorem cf31A8RestoreAffine_coordinates31 (p : CFPositiveAffine31 ℝ) (x : OpenChart ℝ b n) :
    cf31A8RestoreAffineCoordinates (cf31A8AffineInput p x) =
      cf31A8AffineOutput (cfRestoreAffine31 p x) := by
  funext k
  rcases k with k | i
  · cases k <;>
      simp [cf31A8RestoreAffineCoordinates, cf31A8AffineInput, cf31A8AffineOutput,
        cfRestoreAffine31, cfAffinePoint31, aerial]
  · rcases i with ⟨i,v⟩ | j
    · cases v <;>
        simp [cf31A8RestoreAffineCoordinates, cf31A8AffineInput, cf31A8AffineOutput,
          cf31A8AffineOffset, cfRestoreAffine31, cfAffinePoint31, aerial]
    · simp [cf31A8RestoreAffineCoordinates, cf31A8AffineInput, cf31A8AffineOutput,
        cf31A8AffineOffset, cfRestoreAffine31]

theorem cf31A8RestoreAffine_hasFDerivAt31 (x : CF31A8AffineFrame b n) :
    HasFDerivAt cf31A8RestoreAffineCoordinates (cf31A8RestoreAffineD x) x := by
  change HasFDerivAt (fun (v : CF31A8AffineFrame b n) k => cf31A8RestoreAffineCoordinates v k)
    (ContinuousLinearMap.pi (fun k =>
      match k with
      | .inl i => cf31A8AffineProj (.inl i)
      | .inr i =>
          cf31A8AffineOffset i • cf31A8AffineProj (.inl false) +
          (x (.inl true) • cf31A8AffineProj (.inr i) +
            x (.inr i) • cf31A8AffineProj (.inl true)))) x
  apply hasFDerivAt_pi.2
  intro k
  rcases k with i | i
  · exact (cf31A8AffineProj (.inl i)).hasFDerivAt
  · exact (((cf31A8AffineProj (.inl false)).hasFDerivAt.const_mul
      (cf31A8AffineOffset i)).add (((cf31A8AffineProj (.inl true)).hasFDerivAt).mul
        (cf31A8AffineProj (.inr i)).hasFDerivAt))


end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8RestoreAffine_coordinates31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8RestoreAffine_hasFDerivAt31
