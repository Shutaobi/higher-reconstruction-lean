import HigherReconstruction.DiagonalBRTVNativeBoundedShift31

/-! Both transported homogeneous identities compose to the original
bounded identities, before any quotient or passage to H⁰. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]

private theorem shiftCastLoop31 (A : BoundedCoh R) {i : ℤ} (e : i=i)
    (x : A.cochain.X i) : castComponent A e x = x := rfl

theorem nativeShiftOut_after_In31 (A : BoundedCoh R) (n : ℤ) :
    regrade (neg_add_cancel n) (compose (nativeShiftOut31 A n) (nativeShiftIn31 A n)) = idHom A := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [regrade_eval,compose_eval,nativeShiftIn31,nativeShiftOut31,castComponent_trans,
    shiftCastLoop31,idHom,LinearMap.id_apply]

theorem nativeShiftIn_after_Out31 (A : BoundedCoh R) (n : ℤ) :
    regrade (add_neg_cancel n) (compose (nativeShiftIn31 A n) (nativeShiftOut31 A n)) =
      idHom (nativeShift31 A n) := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [regrade_eval,compose_eval,nativeShiftIn31,nativeShiftOut31,nativeShift31_cast,
    castComponent_trans,shiftCastLoop31,idHom,LinearMap.id_apply]

#print axioms nativeShiftOut_after_In31
#print axioms nativeShiftIn_after_Out31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
