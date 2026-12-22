import HigherReconstruction.HHAngularTargetIso

/-! Multiplying by the existing Koszul sign is an explicit involutory
linear equivalence. Keeping its module arbitrary prevents unnecessary
expansion of the actual E₀ cochain and its cut during elaboration. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def actualKoszulPhaseLinearEquiv31 (d : ℤ) : V ≃ₗ[k] V where
  toFun x := koszulSign k d • x
  invFun x := koszulSign k d • x
  left_inv := fun x => sign_smul_involutive (k:=k) d x
  right_inv := fun x => sign_smul_involutive (k:=k) d x
  map_add' x y := smul_add _ x y
  map_smul' r x := smul_comm _ r x

theorem actualKoszulPhaseLinearEquiv_at31 (d : ℤ) (x : V) :
    actualKoszulPhaseLinearEquiv31 (k:=k) d x = koszulSign k d • x := rfl

#print axioms actualKoszulPhaseLinearEquiv_at31
end HigherReconstruction.ContactFormal.HKR.CF.Array
