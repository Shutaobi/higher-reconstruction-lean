import HigherReconstruction.DiagonalSelectedTwFixedRoot
import HigherReconstruction.DiagonalBRTVOrdinary

/-!
# Scaling at every integral degree, including negative degrees
The ambient equivalence is compensated by a power in the *unit
group*, not by a multiplicative map on the underlying field.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
open MvPowerSeries FormalDiagonalHessian BRTV DiagonalWeights
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Z2
open scoped Classical
variable {k R I J : Type} [Field k] [CommRing R] [Algebra k R]
    {F : P k I} {G : P k J} {s : Fibre k R F} {t : Fibre k R G}
    (a : Lift s t)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 8000

def back : Lift t s where
  α := a.α.symm
  u := Units.map a.α.symm.toMonoidHom a.u⁻¹
  commute x := by rw [← a.commute,AlgEquiv.apply_symm_apply]
  square := by
    change (a.α.symm (↑(a.u⁻¹) : P k J))^2 * a.α.symm G = F
    have q := congrArg (fun z : P k J => (↑(a.u⁻¹) : P k J)^2 * z) a.square
    dsimp only at q
    rw [← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul] at q
    rw [← map_pow,← map_mul,← q,AlgEquiv.symm_apply_apply]

def coefficient (n : ℤ) : P k I ≃ₗ[k] P k J where
  toFun x := (↑(a.u ^ n) : P k J) * a.α x
  map_add' x y := by rw [map_add,mul_add]
  map_smul' c x := by rw [map_smul,mul_smul_comm]; rfl
  invFun y := a.α.symm ((↑((a.u ^ n)⁻¹) : P k J) * y)
  left_inv x := by dsimp only; rw [← mul_assoc,Units.inv_mul,one_mul,AlgEquiv.symm_apply_apply]
  right_inv y := by dsimp only; rw [AlgEquiv.apply_symm_apply,← mul_assoc,Units.mul_inv,one_mul]

theorem scales (n : ℤ) (x : P k I) :
    a.coefficient n x = (↑(a.u ^ n) : P k J) * a.α x := rfl

theorem mul_coeff {n m p : ℤ} (h : n+m=p) (x y : P k I) :
    a.coefficient p (x*y) = a.coefficient n x * a.coefficient m y := by
  rw [scales,scales,scales,← h,zpow_add,Units.val_mul,map_mul]
  ring

theorem back_coeff (n : ℤ) (y : P k J) :
    a.back.coefficient n y = (a.coefficient n).symm y := by
  rw [scales]
  change (↑((Units.map a.α.symm.toMonoidHom a.u⁻¹)^n) : P k I) * a.α.symm y =
    a.α.symm ((↑((a.u ^ n)⁻¹) : P k J) * y)
  rw [← map_zpow,inv_zpow,map_mul]
  rfl

theorem forward_back (n : ℤ) (y : P k J) :
    a.coefficient n (a.back.coefficient n y) = y := by
  rw [back_coeff,LinearEquiv.apply_symm_apply]

theorem back_forward (n : ℤ) (x : P k I) :
    a.back.coefficient n (a.coefficient n x) = x := by
  rw [back_coeff,LinearEquiv.symm_apply_apply]

theorem two : a.coefficient 2 F = G := by
  rw [scales,show (2:ℤ) = 1+1 from rfl,zpow_add,zpow_one,Units.val_mul,← pow_two]
  exact a.square

#print axioms back
#print axioms coefficient
#print axioms mul_coeff
#print axioms back_coeff
#print axioms forward_back
#print axioms back_forward
#print axioms two
end HigherReconstruction.Characteristic.K.HExt.Polar.Ambient.Lift
end
