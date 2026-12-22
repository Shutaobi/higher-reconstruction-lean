import HigherReconstruction.DiagonalBRTVActualKoszulAcyclicHomotopyRetract31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroStrictHomotopy31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroStrictRepresentatives31

/-! Typed original strict-class representatives and the already
checked homotopy retract test, without unfolding a big H⁰ iso. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohsAcyclicIso_mapSurj31 (A B : actualKoszulFiniteProjectiveObj31 F) :
    Function.Surjective ((actualKoszulCohsStrictToHZero31 F).map :
      (A ⟶ B) → ((actualKoszulCohsStrictToHZero31 F).obj A ⟶ (actualKoszulCohsStrictToHZero31 F).obj B)) :=
  actualKoszulCohsHZero_strictClassSurj31 (A:=A) (B:=B)

theorem actualKoszulCohs_acyclic_of_strictHZeroRetraction31 (f : A ⟶ B) (g : B ⟶ A)
    (h : (actualKoszulCohsStrictToHZero31 F).map (f ≫ g) = (actualKoszulCohsStrictToHZero31 F).map (𝟙 A))
    (hB : Acyclic B.val.base.cochain) : Acyclic A.val.base.cochain :=
  nativeKoszulAcyclic_of_strictHomotopyRetract31 (A:=A.val) (B:=B.val) f g
    (actualKoszulCohsHZero_strictClassHomotopy31 (f ≫ g) (𝟙 A) h) hB

#print axioms actualKoszulCohsAcyclicIso_mapSurj31
#print axioms actualKoszulCohs_acyclic_of_strictHZeroRetraction31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
