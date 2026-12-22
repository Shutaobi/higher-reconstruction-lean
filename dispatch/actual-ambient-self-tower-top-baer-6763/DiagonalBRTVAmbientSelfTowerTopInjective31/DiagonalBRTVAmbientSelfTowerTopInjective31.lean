import HigherReconstruction.DiagonalBRTVAmbientFiniteExtTestOnSelfTower31
import HigherReconstruction.PeifferExtShift
import Mathlib.Algebra.Category.ModuleCat.Injective

/-! Baer's criterion on the actual top cosyzygy of the already chosen
ambient self-tower. In particular the conclusion is about the source
of this very embedding, not its already-injective coinduced target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian FiniteQuotient.ExtTest
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
local notation "S" => P k I

theorem actualAmbientSelfTowerTop_moduleInjective31 (a : Affine F) :
    Module.Injective S
      (actualInjectiveTowerObject31 k (actualAmbientInjectiveSelfObject31 k I) (Fintype.card I)).V :=
  (actualInjectiveTowerEmbedding31 k (actualAmbientInjectiveSelfObject31 k I) (Fintype.card I)).baer
    (actualAmbientCyclicExtTest_onSelfTower31 a)

theorem actualAmbientSelfTowerTop_bundledInjective31 (a : Affine F) :
    CategoryTheory.Injective
      (ModuleCat.of S
        (actualInjectiveTowerObject31 k (actualAmbientInjectiveSelfObject31 k I) (Fintype.card I)).V) := by
  rw [← Module.injective_iff_injective_object]
  exact actualAmbientSelfTowerTop_moduleInjective31 a

#print axioms actualAmbientSelfTowerTop_moduleInjective31
#print axioms actualAmbientSelfTowerTop_bundledInjective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
