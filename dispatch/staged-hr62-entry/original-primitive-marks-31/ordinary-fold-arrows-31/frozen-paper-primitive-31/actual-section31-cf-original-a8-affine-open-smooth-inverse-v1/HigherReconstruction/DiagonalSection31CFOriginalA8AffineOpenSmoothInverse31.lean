import HigherReconstruction.DiagonalSection31CFOriginalA8AffineRestoreDerivative31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The ordinary part of the actual CF affine quotient has smooth
coordinates and smooth inverse in the previously verified first-aerial
model. This is only the open part of the named published geometry: no
smoothness assertion about a compactification atlas is defined here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31A8ReadAffineCoordinates (x : CF31A8AffineFrame b n) : CF31A8AffineFrame b n
  | .inl k => x (.inl k)
  | .inr (.inl (i, false)) => (x (.inr (.inl (i,false))) - x (.inl false)) / x (.inl true)
  | .inr (.inl (i, true)) => x (.inr (.inl (i,true))) / x (.inl true)
  | .inr (.inr j) => (x (.inr (.inr j)) - x (.inl false)) / x (.inl true)

theorem cf31A8ReadAffine_coordinates31 (U : CFConfPlus31 ℝ b n) :
    cf31A8ReadAffineCoordinates (cf31A8AffineOutput U) =
      cf31A8AffineInput ⟨U.air 0, U.positive 0⟩ (cfNormalizeAffine31 U) := by
  funext i
  rcases i with i | i
  · cases i <;> rfl
  · rcases i with ⟨i,j⟩ | i
    · cases j <;> rfl
    · rfl

theorem cf31A8Affine_restoreBothInverses31 (p : CFPositiveAffine31 ℝ)
    (x : OpenChart ℝ b n) (U : CFConfPlus31 ℝ b n) :
    cf31A8ReadAffineCoordinates (cf31A8RestoreAffineCoordinates (cf31A8AffineInput p x)) =
        cf31A8AffineInput p x ∧
      cf31A8RestoreAffineCoordinates (cf31A8ReadAffineCoordinates (cf31A8AffineOutput U)) =
        cf31A8AffineOutput U := by
  let E := cfOriginalConfigAffineEquiv31 (K := ℝ) (b := b) (m := n)
  let input : CFPositiveAffine31 ℝ × OpenChart ℝ b n → CF31A8AffineFrame b n :=
    fun z => cf31A8AffineInput z.1 z.2
  have hv : E (cfRestoreAffine31 p x) = (p,x) := E.apply_symm_apply (p,x)
  have hw : cfRestoreAffine31 (⟨U.air 0, U.positive 0⟩ : CFPositiveAffine31 ℝ)
      (cfNormalizeAffine31 U) = U := E.symm_apply_apply U
  constructor
  · calc
      _ = cf31A8ReadAffineCoordinates (cf31A8AffineOutput (cfRestoreAffine31 p x)) :=
        congrArg cf31A8ReadAffineCoordinates (cf31A8RestoreAffine_coordinates31 p x)
      _ = input (E (cfRestoreAffine31 p x)) := cf31A8ReadAffine_coordinates31 (cfRestoreAffine31 p x)
      _ = _ := congrArg input hv
  · rw [cf31A8ReadAffine_coordinates31, cf31A8RestoreAffine_coordinates31, hw]

private theorem cf31A8AffineCoord_contDiff31 (i : Sum Bool (Slot b n)) :
    ContDiff ℝ ⊤ (fun x : CF31A8AffineFrame b n => x i) :=
  contDiff_apply ℝ ℝ i

theorem cf31A8ReadAffine_contDiffAt31 (x : CF31A8AffineFrame b n)
    (hx : 0 < x (.inl true)) : ContDiffAt ℝ ⊤ cf31A8ReadAffineCoordinates x := by
  apply contDiffAt_pi.2
  intro i
  have h : ContDiffAt ℝ ⊤ (fun y : CF31A8AffineFrame b n => y (.inl true)) x :=
    (cf31A8AffineCoord_contDiff31 (.inl true)).contDiffAt
  rcases i with i | i
  · exact (cf31A8AffineCoord_contDiff31 (.inl i)).contDiffAt
  · rcases i with ⟨i,j⟩ | i
    · cases j
      · exact (((cf31A8AffineCoord_contDiff31 (.inr (.inl (i,false)))).sub
          (cf31A8AffineCoord_contDiff31 (.inl false))).contDiffAt).div h hx.ne'
      · exact ((cf31A8AffineCoord_contDiff31 (.inr (.inl (i,true)))).contDiffAt).div h hx.ne'
    · exact (((cf31A8AffineCoord_contDiff31 (.inr (.inr i))).sub
        (cf31A8AffineCoord_contDiff31 (.inl false))).contDiffAt).div h hx.ne'

theorem cf31A8RestoreAffine_contDiff31 :
    ContDiff ℝ ⊤ (cf31A8RestoreAffineCoordinates (b := b) (n := n)) := by
  apply contDiff_pi.2
  intro i
  rcases i with i | i
  · exact cf31A8AffineCoord_contDiff31 (.inl i)
  · have hh := (cf31A8AffineCoord_contDiff31 (.inl true : Sum Bool (Slot b n))).mul
      (cf31A8AffineCoord_contDiff31 (.inr i))
    have ha := cf31A8AffineCoord_contDiff31 (.inl false : Sum Bool (Slot b n))
    rcases i with ⟨i,j⟩ | i
    · cases j with
      | false =>
        change ContDiff ℝ ⊤ (fun x : CF31A8AffineFrame b n =>
          (1 : ℝ) * x (.inl false) + x (.inl true) * x (.inr (.inl (i,false))))
        simpa only [one_mul] using ha.add hh
      | true =>
        change ContDiff ℝ ⊤ (fun x : CF31A8AffineFrame b n =>
          (0 : ℝ) * x (.inl false) + x (.inl true) * x (.inr (.inl (i,true))))
        simpa only [zero_mul, zero_add] using hh
    · change ContDiff ℝ ⊤ (fun x : CF31A8AffineFrame b n =>
        (1 : ℝ) * x (.inl false) + x (.inl true) * x (.inr (.inr i)))
      simpa only [one_mul] using ha.add hh

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8ReadAffine_coordinates31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8Affine_restoreBothInverses31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8ReadAffine_contDiffAt31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A8RestoreAffine_contDiff31
