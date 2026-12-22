import HigherReconstruction.DiagonalBRTVExactDrinfeldStrictClosedDirectInvert31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirect31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeMatrix31

/-! Apply the fully typed actual acyclic split-cone inversion to
the real projective strict arrow, then transport through the
whole equality to the original strict ingress. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

variable {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)

theorem actualKoszulCohsFirstDrinfeldLiftStrictDirectQuasiIsIso31
    (hf : actualKoszulCohsProjectiveQuasi31 F f) :
    IsIso ((actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).map f) := by
  let c : (actualKoszulFiniteProjectiveCohsTable31 F).Test A B (actualKoszulCohsProjectiveCone31 f) :=
    actualKoszulCohsProjectiveConeTest31 f
  unfold actualKoszulCohsFirstDrinfeldLiftStrictDirect31
  exact TableHomLift31.exactDrinfeldStrictClosedDirectIsIso31
    (L:=actualKoszulFiniteProjectiveCohsTable31 F) (C:=actualKoszulFiniteProjectiveObj31 F)
    (X:=A) (Y:=B) (Z:=actualKoszulCohsProjectiveCone31 f) Q id
      (fun {_ _} g => actualCohsFoldSourceStrictCycle31 g) (fun _ => rfl)
      (fun {_ _ _} g t => actualKoszulCohsSourceStrictCycle_comp31 g t)
      f c (actualKoszulCohsProjectiveConeTest_f31 f) (actualKoszulCohsProjectiveConeMatrix31 f)
      ((actualKoszulCohsProjectiveCone_acyclic_iff31 f).mpr hf)

theorem actualKoszulCohsFirstDrinfeldLiftStrictQuasiIsIso31
    (hf : actualKoszulCohsProjectiveQuasi31 F f) :
    IsIso ((actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).map f) :=
  Eq.mp (congrArg
    (fun J : actualKoszulFiniteProjectiveObj31 F ⥤ Table.OriginalHZeroObj31 Q.dg => IsIso (J.map f))
    (actualKoszulCohsFirstDrinfeldLiftStrictDirect_eq31 Q).symm)
      (actualKoszulCohsFirstDrinfeldLiftStrictDirectQuasiIsIso31 Q f hf)

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictDirectQuasiIsIso31
#print axioms actualKoszulCohsFirstDrinfeldLiftStrictQuasiIsIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
