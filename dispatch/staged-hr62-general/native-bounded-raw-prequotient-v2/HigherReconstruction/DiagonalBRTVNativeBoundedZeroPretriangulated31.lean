import HigherReconstruction.DiagonalBRTVNativeBoundedZeroCones31
import HigherReconstruction.DiagonalBRTVNativeBoundedShiftCompose31
import HigherReconstruction.DiagonalBRTVAdmitShift

/-! The very same original bounded dg prequotient has its actual cones
and all integral shifts. Both structures are provided before adjoining
any contractions. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh PointRecovery.Morita
open DiagonalClasses (cls)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop)
local notation "T" => nativeBoundedZeroTable31 k K

theorem nativeBoundedZeroShift31 (A : BoundedCoh R) (n : ℤ) :
    (T).Shift (nativeShift31 A n) A n := by
  let B := nativeShift31 A n
  let u : (T).ZMap B A n :=
    nativeBoundedZeroCycle31 k K n (nativeShiftOut31 A n) (nativeShiftOut31_closed A n)
  let v : (T).ZMap A B (-n) :=
    nativeBoundedZeroCycle31 k K (-n) (nativeShiftIn31 A n) (nativeShiftIn31_closed A n)
  refine ⟨Table.degreeZero u,Table.degreeZero v,?_,?_⟩
  · have he : (T).m (neg_add_cancel n) v.val u.val = (T).id B := by
      change nativeZeroMul31 k K (neg_add_cancel n) (ULift.up (nativeShiftIn31 A n))
        (ULift.up (nativeShiftOut31 A n)) = ULift.up (idHom B)
      rw [nativeZeroMul_read31]
      exact congrArg ULift.up (nativeShiftIn_after_Out31 A n)
    exact ((T).comp_cls (neg_add_cancel n) v u).trans
      (congrArg (cls ((T).hom B B) 0) (Subtype.ext he))
  · have he : (T).m (add_neg_cancel n) u.val v.val = (T).id A := by
      change nativeZeroMul31 k K (add_neg_cancel n) (ULift.up (nativeShiftOut31 A n))
        (ULift.up (nativeShiftIn31 A n)) = ULift.up (idHom A)
      rw [nativeZeroMul_read31]
      exact congrArg ULift.up (nativeShiftOut_after_In31 A n)
    exact ((T).comp_cls (add_neg_cancel n) u v).trans
      (congrArg (cls ((T).hom A A) 0) (Subtype.ext he))

theorem nativeBoundedZeroPretriangulated31 : (T).Pretriangulated :=
  ⟨fun A n => ⟨nativeShift31 A n,nativeBoundedZeroShift31 k K A n⟩,
    nativeBoundedZeroCones31 k K⟩

#print axioms nativeBoundedZeroShift31
#print axioms nativeBoundedZeroPretriangulated31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
