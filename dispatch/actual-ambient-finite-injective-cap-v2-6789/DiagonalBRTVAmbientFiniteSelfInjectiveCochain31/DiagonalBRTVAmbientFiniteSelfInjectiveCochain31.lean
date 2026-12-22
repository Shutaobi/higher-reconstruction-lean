import HigherReconstruction.DiagonalBRTVOrdinaryInjectiveTowerCapInteger31
import HigherReconstruction.DiagonalBRTVAmbientSelfTowerTopInjective31

/-! Cap the actual ambient self tower at its own injective cosyzygy.
This is only the finite ambient P cochain, not a quotient R bound. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower FiniteQuotient.ExtTest
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
local notation "S" => P k I

def actualAmbientFiniteSelfInjectiveCap31 (a : Affine F) :
    ActualInjectiveTowerCap31 k (actualAmbientInjectiveSelfObject31 k I) (Fintype.card I) :=
  actualInjectiveTowerCapOfTop31 k (Fintype.card I) (actualAmbientInjectiveSelfObject31 k I)
    (actualAmbientSelfTowerTop_moduleInjective31 a)

def actualAmbientFiniteSelfInjectiveCochain31 (a : Affine F) : Cochain.{u,u} S :=
  actualInjectiveTowerCapCochain31 k (actualAmbientFiniteSelfInjectiveCap31 a)

def actualAmbientFiniteSelfInjectiveAug31 (a : Affine F) :
    S →ₗ[S] (actualAmbientFiniteSelfInjectiveCochain31 a).X 0 :=
  actualInjectiveTowerCapCochainAug31 k (actualAmbientFiniteSelfInjectiveCap31 a)

theorem actualAmbientFiniteSelfInjectiveAug_mono31 (a : Affine F) :
    Function.Injective (actualAmbientFiniteSelfInjectiveAug31 a) :=
  (actualAmbientFiniteSelfInjectiveCap31 a).aug_mono

theorem actualAmbientFiniteSelfInjectiveAug_exact31 (a : Affine F) :
    Function.Exact (actualAmbientFiniteSelfInjectiveAug31 a)
      ((actualAmbientFiniteSelfInjectiveCochain31 a).d 0) :=
  actualInjectiveTowerCapCochain_augExact31 k (actualAmbientFiniteSelfInjectiveCap31 a)

theorem actualAmbientFiniteSelfInjectiveCochain_succExact31 (a : Affine F) (j : ℕ) :
    Function.Exact ((actualAmbientFiniteSelfInjectiveCochain31 a).d (Int.ofNat j))
      ((actualAmbientFiniteSelfInjectiveCochain31 a).d (Int.ofNat j+1)) :=
  actualInjectiveTowerCapCochain_succExact31 k (actualAmbientFiniteSelfInjectiveCap31 a) j

theorem actualAmbientFiniteSelfInjectiveCochain_term31 (a : Affine F) (i : ℤ) :
    CategoryTheory.Injective (actualAmbientModuleCatAt31 (actualAmbientFiniteSelfInjectiveCochain31 a) i) := by
  change CategoryTheory.Injective (ModuleCat.of S ((actualAmbientFiniteSelfInjectiveCochain31 a).X i))
  rw [← Module.injective_iff_injective_object]
  exact actualInjectiveTowerCapCochain_moduleInjective31 k (actualAmbientFiniteSelfInjectiveCap31 a) i

theorem actualAmbientFiniteSelfInjectiveCochain_top31 (a : Affine F) :
    (actualAmbientFiniteSelfInjectiveCap31 a).term (Fintype.card I) =
      actualInjectiveTowerObject31 k (actualAmbientInjectiveSelfObject31 k I) (Fintype.card I) :=
  (actualAmbientFiniteSelfInjectiveCap31 a).top

theorem actualAmbientFiniteSelfInjectiveCochain_beforeTop31 (a : Affine F) (j : ℕ)
    (hj : j < Fintype.card I) :
    (actualAmbientFiniteSelfInjectiveCap31 a).term j =
      actualInjectiveTowerTargetObject31 k (actualAmbientInjectiveSelfObject31 k I) j :=
  (actualAmbientFiniteSelfInjectiveCap31 a).before_top j hj

theorem actualAmbientFiniteSelfInjectiveCochain_negative31 (a : Affine F) (j : ℕ) :
    Subsingleton ((actualAmbientFiniteSelfInjectiveCochain31 a).X (Int.negSucc j)) :=
  actualInjectiveTowerCapCochain_negative31 k (actualAmbientFiniteSelfInjectiveCap31 a) j

theorem actualAmbientFiniteSelfInjectiveCochain_above31 (a : Affine F) (j : ℕ)
    (hj : Fintype.card I < j) :
    Subsingleton ((actualAmbientFiniteSelfInjectiveCochain31 a).X (Int.ofNat j)) :=
  actualInjectiveTowerCapCochain_above31 k (actualAmbientFiniteSelfInjectiveCap31 a) j hj

#print axioms actualAmbientFiniteSelfInjectiveAug_mono31
#print axioms actualAmbientFiniteSelfInjectiveAug_exact31
#print axioms actualAmbientFiniteSelfInjectiveCochain_succExact31
#print axioms actualAmbientFiniteSelfInjectiveCochain_term31
#print axioms actualAmbientFiniteSelfInjectiveCochain_top31
#print axioms actualAmbientFiniteSelfInjectiveCochain_beforeTop31
#print axioms actualAmbientFiniteSelfInjectiveCochain_negative31
#print axioms actualAmbientFiniteSelfInjectiveCochain_above31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
