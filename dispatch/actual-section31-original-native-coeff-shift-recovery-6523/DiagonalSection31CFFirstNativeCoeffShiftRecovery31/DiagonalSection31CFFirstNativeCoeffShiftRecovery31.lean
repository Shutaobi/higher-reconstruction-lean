import HigherReconstruction.HHAngularAxisLaurent
import HigherReconstruction.HHBarMonoEvenMul

/-! Recover a fixed-word CF coefficient from its column with the common
input period removed. This uses the original Palette.shift_basic and
the original Laurent output tags; it is independent of odd evaluation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold (shift)
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (P : Palette k I)

theorem printedCFFirstNativeCoeffShiftRecovery31 (e : Fin n → ℤ)
    (x : Exterior k I) (y : P.S × ℤ) :
    P.basic.repr (period k (-degreeSum Finset.univ e) • x) y =
      P.basic.repr x (y.1,y.2+degreeSum Finset.univ e) := by
  let r := degreeSum Finset.univ e
  let t : P.S × ℤ := (y.1,y.2+r)
  have hinj : Function.Injective (fun a : P.S × ℤ => (a.1,a.2+(-r))) := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    change (a,i+(-r)) = (b,j+(-r)) at h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1,add_right_cancel h.2⟩
  have ht : (t.1,t.2+(-r)) = y := by
    apply Prod.ext
    · rfl
    · change y.2+r+(-r) = y.2
      omega
  change P.basic.repr (period k (-r) • x) y = P.basic.repr x t
  rw [← P.shift_basic (-r) x]
  simpa only [shift,Finsupp.lmapDomain_apply,ht] using
    Finsupp.mapDomain_apply hinj (P.basic.repr x) t

#print axioms printedCFFirstNativeCoeffShiftRecovery31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
