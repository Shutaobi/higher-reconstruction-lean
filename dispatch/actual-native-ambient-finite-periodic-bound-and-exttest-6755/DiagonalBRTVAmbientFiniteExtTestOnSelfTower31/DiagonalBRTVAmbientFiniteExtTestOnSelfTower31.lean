import HigherReconstruction.DiagonalBRTVAmbientFiniteExtTest31
import HigherReconstruction.DiagonalBRTVAmbientInjectiveTowerLowExact31

/-! Read the finite test on the same already constructed ordinary
ambient self-tower. Its terminal lifting predicates are the original
ones; no new embedding is chosen in this file. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian FiniteQuotient.ExtTest
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
local notation "S" => P k I

theorem actualAmbientFiniteExtTest_onSelfTower31 (a : Affine F) (M : Type u)
    [AddCommGroup M] [Module S M] [Module.Finite S M] :
    (actualInjectiveTowerEmbedding31 k (actualAmbientInjectiveSelfObject31 k I) (Fintype.card I)).Lifts M := by
  let Q := actualAmbientInjectiveSelfObject31 k I
  have h := congrArg (fun T : FiniteQuotient.ExtTest.Object S => (inc k T).Lifts M)
    (actualInjectiveTowerObject_iterate31 k Q (Fintype.card I))
  exact h.mpr (actualAmbientFiniteExtTest31 a M Q)

theorem actualAmbientCyclicExtTest_onSelfTower31 (a : Affine F) (U : Ideal S) :
    (actualInjectiveTowerEmbedding31 k (actualAmbientInjectiveSelfObject31 k I) (Fintype.card I)).Lifts
      (S ⧸ U) := by
  letI : Module.Finite S (S ⧸ U) := Module.Finite.of_surjective U.mkQ U.mkQ_surjective
  exact actualAmbientFiniteExtTest_onSelfTower31 a (S ⧸ U)

#print axioms actualAmbientFiniteExtTest_onSelfTower31
#print axioms actualAmbientCyclicExtTest_onSelfTower31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
