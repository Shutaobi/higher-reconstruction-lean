import HigherReconstruction.DiagonalBRTVDrinfeld34LiftHZeroRetraction31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicStrictHZeroRetraction31

/-! A true isomorphism of original projective Cohs H⁰ labels preserves
acyclicity of the original underlying K complex. The homotopy retract
is read from actual strict representatives, not from q₁. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohs_acyclic_of_HZeroIso31
    (e : (actualKoszulCohsStrictToHZero31 F).obj A ≅ (actualKoszulCohsStrictToHZero31 F).obj B)
    (hB : Acyclic B.val.base.cochain) : Acyclic A.val.base.cochain := by
  obtain ⟨f,g,h⟩ := drinfeld34LiftHZeroRetraction31 (actualKoszulCohsStrictToHZero31 F)
    (actualKoszulCohsAcyclicIso_mapSurj31 A B) (actualKoszulCohsAcyclicIso_mapSurj31 B A) e
  have h' : Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=A) (f ≫ g)) =
      Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=A) (𝟙 A)) := h
  exact actualKoszulCohs_acyclic_of_strictHZeroRetraction31 f g h' hB

#print axioms actualKoszulCohs_acyclic_of_HZeroIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
