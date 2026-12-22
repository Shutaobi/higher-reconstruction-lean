import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorRows31

/-! The existing native [-1] predecessor coordinates have a literal
inverse and transport the acyclic condition, with the same sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower
open DiagonalEnriched (Acyclic)
universe u
variable {R : Type u} [CommRing R]

def actualNativeConePredShiftInputInv31 (D : BoundedCoh R) (i : ℤ) :
    (nativeShift31 D (-1)).cochain.X (i+1) →ₗ[R] D.cochain.X i :=
  castComponent D (show (i+1)+(-1) = i by omega)

private theorem actualNativeConePredShiftCast_loop31 (D : BoundedCoh R) {i j : ℤ}
    (e : i = j) (x : D.cochain.X i) :
    castComponent D e.symm (castComponent D e x) = x := by
  cases e
  rfl

theorem actualNativeConePredShiftInput_inv_apply31 (D : BoundedCoh R) (i : ℤ)
    (x : D.cochain.X i) :
    actualNativeConePredShiftInputInv31 D i (actualNativeConePredShiftInput31 D i x) = x :=
  actualNativeConePredShiftCast_loop31 D (show i = (i+1)+(-1) by omega) x

theorem actualNativeConePredShiftInput_apply_inv31 (D : BoundedCoh R) (i : ℤ)
    (x : (nativeShift31 D (-1)).cochain.X (i+1)) :
    actualNativeConePredShiftInput31 D i (actualNativeConePredShiftInputInv31 D i x) = x :=
  actualNativeConePredShiftCast_loop31 D (show (i+1)+(-1) = i by omega) x

theorem actualNativeConePredShiftInput_cycle31 (D : BoundedCoh R) (i : ℤ)
    (x : D.cochain.X i) :
    (nativeShift31 D (-1)).cochain.d (i+1) (actualNativeConePredShiftInput31 D i x) = 0 ↔
      D.cochain.d i x = 0 := by
  rw [actualNativeConePredShiftInput_d31, neg_eq_zero]
  constructor
  · intro h
    have e := congrArg (actualNativeConePredShiftInputInv31 D (i+1)) h
    simpa only [actualNativeConePredShiftInput_inv_apply31, map_zero] using e
  · intro h
    rw [h,map_zero]

theorem actualNativeConePredShiftMinusOne_acyclic31 (D : BoundedCoh R)
    (hD : Acyclic D.cochain) : Acyclic (nativeShift31 D (-1)).cochain := by
  intro n x hx
  obtain ⟨i,hi⟩ : ∃ i : ℤ, i+1 = n := ⟨n-1, by omega⟩
  subst n
  let z := actualNativeConePredShiftInputInv31 D (i+1) x
  have hz : actualNativeConePredShiftInput31 D (i+1) z = x :=
    actualNativeConePredShiftInput_apply_inv31 D (i+1) x
  have hz0 : D.cochain.d (i+1) z = 0 :=
    (actualNativeConePredShiftInput_cycle31 D (i+1) z).mp (by rw [hz]; exact hx)
  obtain ⟨a,ha⟩ := hD i z hz0
  refine ⟨-(actualNativeConePredShiftInput31 D i a),?_⟩
  rw [map_neg, actualNativeConePredShiftInput_d31, ha, neg_neg, hz]

#print axioms actualNativeConePredShiftInput_inv_apply31
#print axioms actualNativeConePredShiftInput_apply_inv31
#print axioms actualNativeConePredShiftInput_cycle31
#print axioms actualNativeConePredShiftMinusOne_acyclic31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
