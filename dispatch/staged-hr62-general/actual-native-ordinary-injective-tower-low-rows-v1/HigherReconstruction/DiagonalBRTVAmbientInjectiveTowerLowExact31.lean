import HigherReconstruction.DiagonalBRTVOrdinaryInjectiveTowerInteger31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeCochain31
import Mathlib.Algebra.Category.ModuleCat.Injective

/-! Supply the actual ambient power-series ring and its own unbounded
injective tower to the original degree-one comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower FiniteQuotient.ExtTest
universe u
variable (k I : Type u) [Field k]
local notation "S" => P k I

abbrev actualAmbientInjectiveSelfObject31 : FiniteQuotient.ExtTest.Object S :=
  { V := S }

abbrev actualAmbientInjectiveTower31 : Cochain.{u,u} S :=
  actualInjectiveTowerCochain31 k (actualAmbientInjectiveSelfObject31 k I)

def actualAmbientInjectiveTowerAugmentation31 :
    S →ₗ[S] (actualAmbientInjectiveTower31 k I).X 0 :=
  (actualInjectiveTowerEmbedding31 k (actualAmbientInjectiveSelfObject31 k I) 0).ι

theorem actualAmbientInjectiveTowerAugmentation_injective31 :
    Function.Injective (actualAmbientInjectiveTowerAugmentation31 k I) :=
  (actualInjectiveTowerEmbedding31 k (actualAmbientInjectiveSelfObject31 k I) 0).mono

theorem actualAmbientInjectiveTowerAugmentation_exact31 :
    Function.Exact (actualAmbientInjectiveTowerAugmentation31 k I)
      ((actualAmbientInjectiveTower31 k I).d 0) :=
  actualInjectiveTowerAugmentation_exact31 k (actualAmbientInjectiveSelfObject31 k I)

theorem actualAmbientInjectiveTower_lowExact31 :
    Function.Exact ((actualAmbientInjectiveTower31 k I).d 0)
      ((actualAmbientInjectiveTower31 k I).d (0+1)) :=
  actualInjectiveTowerCochain_exactAtSucc31 k (actualAmbientInjectiveSelfObject31 k I) 0

theorem actualAmbientInjectiveTower_moduleInjective31 (n : ℕ) :
    Module.Injective S ((actualAmbientInjectiveTower31 k I).X (Int.ofNat n)) :=
  (actualInjectiveTowerEmbedding31 k (actualAmbientInjectiveSelfObject31 k I) n).inj

theorem actualAmbientInjectiveTower_bundledInjective31 (n : ℕ) :
    CategoryTheory.Injective (actualAmbientModuleCatAt31 (actualAmbientInjectiveTower31 k I) (Int.ofNat n)) := by
  change CategoryTheory.Injective (ModuleCat.of S ((actualAmbientInjectiveTower31 k I).X (Int.ofNat n)))
  rw [← Module.injective_iff_injective_object]
  exact actualAmbientInjectiveTower_moduleInjective31 k I n

#print axioms actualAmbientInjectiveTowerAugmentation31
#print axioms actualAmbientInjectiveTowerAugmentation_injective31
#print axioms actualAmbientInjectiveTowerAugmentation_exact31
#print axioms actualAmbientInjectiveTower_lowExact31
#print axioms actualAmbientInjectiveTower_bundledInjective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
