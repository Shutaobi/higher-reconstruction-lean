import HigherReconstruction.PaperJoins.Sec033ActualRelativePointIntervalTensorCoefficientRange
import HigherReconstruction.PaperJoins.Sec033ActualRelativeImageLocusAllDimensions
import HigherReconstruction.PaperJoins.Sec031ActualOmegaOneMarkedOldLinesEquiv
import HigherReconstruction.HRFormsAxis

/-! The range condition in dimension zero and one is exactly the old
scalar/polyvector polynomial coefficient condition, for any of the
native actual Ops. In dimension one use both true rows and the fixed
minus sign, rather than dropping the evolution coefficient. -/
noncomputable section
namespace HigherReconstruction.HRForms.RelativeWindowOps33
open HigherReconstruction.OddRoof.CompletedInterval
open scoped TensorProduct Classical
variable {k : Type} [Field k] [CharZero k] {A : Ops k} (S : RelativeWindowOps33 A)
set_option maxHeartbeats 1100000

omit [CharZero k] in
theorem zeroRange_nativePoint_iff33 (x : A.Zero 0) :
    S.zeroRange x ↔ ∀ m,A.nativePointWindow31 x m∈S.space 1 m := by
  constructor
  · intro h m
    exact (tensorRange_nativePoint33 (S.space 1 m) ((x 0).val m)).mp (h 0 m)
  · intro h a m
    by_cases e : a=0
    · subst a
      exact (tensorRange_nativePoint33 (S.space 1 m) ((x 0).val m)).mpr (h m)
    · have hz : x a=0 := (A.D (-(a:ℤ)+1)).zeroOther a (by exact_mod_cast e) (x a)
      rw [hz]
      exact (relativeTensorRange33 (S.space (-(a:ℤ)+1) m) (U:=↥(piece k 0 a))).zero_mem

theorem zeroRange_nativeInterval_iff33 (z : A.Zero 1) :
    S.zeroRange z ↔
      ∀ m i, expand k ((A.D 1).G m) ((intervalPairRead31 A z).1.val m) i∈S.space 1 m ∧
        expand k ((A.D 0).G m) ((intervalPairRead31 A z).2.val m) i∈S.space 0 m := by
  constructor
  · intro h m i
    obtain ⟨a,b⟩ := intervalPairReadCut31 A z m
    rw [a,b]
    exact ⟨(tensorRange_nativeIntervalZero33 (S.space 1 m) ((z 0).val m)).mp (h 0 m) i,
      (tensorRange_nativeIntervalOne33 (S.space 0 m) ((z 1).val m)).mp (h 1 m) i⟩
  · intro h a m
    cases a with
    | zero =>
      apply (tensorRange_nativeIntervalZero33 (S.space 1 m) ((z 0).val m)).mpr
      intro i
      have t := (h m i).1
      rw [(intervalPairReadCut31 A z m).1] at t
      exact t
    | succ a =>
      cases a with
      | zero =>
        apply (tensorRange_nativeIntervalOne33 (S.space 0 m) ((z 1).val m)).mpr
        intro i
        have t := (h m i).2
        rw [(intervalPairReadCut31 A z m).2] at t
        exact t
      | succ a =>
        rw [intervalCompletedHighZero31 A z (a+1+1) (by omega)]
        exact (relativeTensorRange33 (S.space (-((a+1+1:ℕ):ℤ)+1) m)
          (U:=↥(piece k 1 (a+1+1)))).zero_mem

#print axioms zeroRange_nativePoint_iff33
#print axioms zeroRange_nativeInterval_iff33
end HigherReconstruction.HRForms.RelativeWindowOps33
