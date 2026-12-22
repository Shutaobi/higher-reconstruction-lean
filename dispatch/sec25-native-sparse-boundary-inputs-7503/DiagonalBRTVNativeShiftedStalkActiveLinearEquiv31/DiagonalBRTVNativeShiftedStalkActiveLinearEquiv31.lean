import HigherReconstruction.DiagonalBRTVNativeShiftedStalkSparseRow31

/-! The unique active component of the actual native stalk shifted by
j+1 is exactly the original degree-zero coherent module. No choice
of a new stalk is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower SYStalk.StalkBounded
universe u
variable {R : Type u} [CommRing R]

private def actualNativeShiftedStalk_carrierEquiv31 (A : Cochain.{u,u} R)
    {i j : ℤ} (e : i = j) : A.X i ≃ₗ[R] A.X j := by
  cases e
  exact LinearEquiv.refl R _

def actualNativeShiftedStalkActiveLinearEquiv31 (M : Coh R) (j : ℕ) :
    (nativeShift31 (object M) ((j : ℤ)+1)).cochain.X (Int.negSucc j) ≃ₗ[R] M.M :=
  actualNativeShiftedStalk_carrierEquiv31 (object M).cochain
    (show Int.negSucc j + ((j : ℤ)+1) = 0 from by omega)

#print axioms actualNativeShiftedStalkActiveLinearEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
