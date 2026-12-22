import HigherReconstruction.DiagonalBRTVNativeBoundedShift31

/-! Both transported homogeneous identities compose to the original
bounded identities, before any quotient or passage to H⁰. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R]

private theorem shiftCastQuadrangle31 (A : BoundedCoh R) {i j l m : ℤ}
    (e₁ : i=j) (e₂ : j=l) (e₃ : l=m) (e₄ : m=i) (x : A.cochain.X i) :
    castComponent A e₄ (castComponent A e₃ (castComponent A e₂ (castComponent A e₁ x))) = x := by
  cases e₁
  cases e₂
  cases e₃
  rfl

theorem nativeShiftOut_after_In31 (A : BoundedCoh R) (n : ℤ) :
    regrade (neg_add_cancel n) (compose (nativeShiftOut31 A n) (nativeShiftIn31 A n)) = idHom A := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [regrade_eval,compose_eval,nativeShiftIn31,nativeShiftOut31,idHom]
  exact shiftCastQuadrangle31 A _ _ _ _ x

theorem nativeShiftIn_after_Out31 (A : BoundedCoh R) (n : ℤ) :
    regrade (add_neg_cancel n) (compose (nativeShiftIn31 A n) (nativeShiftOut31 A n)) =
      idHom (nativeShift31 A n) := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [regrade_eval,compose_eval,nativeShiftIn31,nativeShiftOut31,nativeShift31_cast,idHom]
  exact shiftCastQuadrangle31 A _ _ _ _ x

#print axioms nativeShiftOut_after_In31
#print axioms nativeShiftIn_after_Out31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
