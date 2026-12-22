import HigherReconstruction.DiagonalBRTVTableHomLiftSplitTest31
import HigherReconstruction.DiagonalBRTVTestContractibleConeInvert31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeMatrix31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLiftHZero31

/-! The genuine sized first dg ingress inverts the original strict
quasi maps. Its given epsilon kills their actual native represented
cones; no ordinary universal-localization law is used here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTable liftHZeroEquiv31 liftHZeroEquiv31_cls upCycleGrade31 upTest31 upSplitCone31)
open DiagonalClasses (onH onH_cls onCycles cls)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)

theorem actualKoszulCohsFirstDrinfeldLiftStrictQuasiInvertible31
    (hf : actualKoszulCohsProjectiveQuasi31 F f) :
    Q.dg.Invertible (show Q.dg.Hom A B 0 from
      (actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).map f) := by
  let L := actualKoszulFiniteProjectiveCohsTable31 F
  let c := actualKoszulCohsProjectiveConeTest31 f
  let d := actualKoszulCohsProjectiveConeMatrix31 f
  let t := Q.ingress.pushTest (upTest31 c)
  let T := actualKoszulCohsProjectiveCone31 f
  have hT := (actualKoszulCohsProjectiveCone_acyclic_iff31 f).mpr hf
  have ht : t.represents := (Q.ingress.pushSplit (upSplitCone31 d)).represents
  have hi : Q.dg.Invertible (Table.degreeZero t.f) :=
    t.invertible_of_contraction31 ht (Q.epsilon T hT) (Q.d_epsilon T hT)
  let x := actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f
  have ex : (upTest31 c).f = upCycleGrade31 (L.hom A B) 0 x :=
    Subtype.ext (congrArg (fun z : L.ZMap A B 0 => ULift.up z.val) (actualKoszulCohsProjectiveConeTest_f31 f))
  change Q.dg.Invertible (onH (Q.ingress.map A B) 0 (liftHZeroEquiv31 L A B (cls (L.hom A B) 0 x)))
  rw [liftHZeroEquiv31_cls,onH_cls,← ex]
  exact hi

theorem actualKoszulCohsFirstDrinfeldLiftStrictQuasiIsIso31
    (hf : actualKoszulCohsProjectiveQuasi31 F f) :
    IsIso ((actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).map f) :=
  (Table.originalHZero_isIso_iff31 Q.dg _).mpr (actualKoszulCohsFirstDrinfeldLiftStrictQuasiInvertible31 Q f hf)

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictQuasiInvertible31
#print axioms actualKoszulCohsFirstDrinfeldLiftStrictQuasiIsIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
