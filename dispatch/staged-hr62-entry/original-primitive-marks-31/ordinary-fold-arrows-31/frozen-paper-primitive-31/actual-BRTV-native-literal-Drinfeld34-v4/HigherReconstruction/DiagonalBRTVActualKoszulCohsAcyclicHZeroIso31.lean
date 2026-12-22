import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicHZeroRetractionMapRead31
import HigherReconstruction.DiagonalBRTVDrinfeld34PropLiftHZeroRetraction31

/-! A true isomorphism of original projective Cohs H⁰ labels preserves
acyclicity of the original underlying K complex. The only exact local
operation is the already verified strict-map homotopy retraction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohs_acyclic_of_HZeroIso31
    (e : (actualKoszulCohsStrictToHZero31 F).obj A ≅ (actualKoszulCohsStrictToHZero31 F).obj B)
    (hB : Acyclic B.val.base.cochain) : Acyclic A.val.base.cochain :=
  drinfeld34PropLiftHZeroRetraction31 (C:=actualKoszulFiniteProjectiveObj31 F)
    (D:=Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F))
    (actualKoszulCohsStrictToHZero31 F) (fun X => Acyclic X.val.base.cochain) (A:=A) (B:=B)
    (actualKoszulCohsAcyclicIso_mapSurj31 A B) (actualKoszulCohsAcyclicIso_mapSurj31 B A)
    (actualKoszulCohs_acyclic_of_HZeroRetractionMap31 (A:=A) (B:=B)) e hB

#print axioms actualKoszulCohs_acyclic_of_HZeroIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
