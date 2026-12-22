import HigherReconstruction.DiagonalBRTVNativeWordShifts31
import HigherReconstruction.DiagonalBRTVNativeIntegralShiftChain31

/-! Naturality on the actual zero words: the positive degree-one
component is the literal shift-out, and the shifted arrow is the
same underlying chain map read one degree later. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh PointRecovery.Morita
open DiagonalTower (Chain)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)

theorem nativeWordPositiveShiftOut_m_natural31 {A B : BoundedCoh R}
    (f : Chain A.cochain B.cochain) :
    (nativeWordTable31 k K).m (zero_add (1 : ℤ))
        (zeroWord k K (ofChain (A:=A) (B:=B) f).val)
        (zeroWord k K (nativeShiftOut31 A 1)) =
      (nativeWordTable31 k K).m (add_zero (1 : ℤ))
        (zeroWord k K (nativeShiftOut31 B 1))
        (zeroWord k K
          (ofChain (A:=nativeShift31 A 1) (B:=nativeShift31 B 1)
            (nativeShiftChain31 (A:=A) (B:=B) f 1)).val) := by
  rw [nativeWord_m_zeroWords31, nativeWord_m_zeroWords31]
  refine congrArg
    (fun v : Homogeneous (nativeShift31 A 1) B 1 => zeroWord k K v) ?_
  funext i
  apply LinearMap.ext
  intro x
  exact (show f.app (i + 1) x = f.app (i + 1) x from rfl)

#print axioms nativeWordPositiveShiftOut_m_natural31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
