import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralDgReadback31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralAcyclic31

/-! The actual strict dg Fold has a distinguished epsilon for every
genuinely acyclic projective source object, with the original d epsilon
= identity. This does not assert the dg quotient comparison or a
contraction on arbitrary perfect K objects. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I]

open DiagonalEnriched (Acyclic)

def actualCohsFoldAcyclicDgGenerators31 (F : P k I) :
    Table.CohsStrictDgAcyclicWitnesses31 (actualCohsFoldLiteralDgReadback31 F)
      (fun A => Acyclic A.val.base.cochain) where
  epsilon A h := Classical.choose (actualCohsFoldLiteral_acyclicContract31 A h)
  d_epsilon A h := Classical.choose_spec (actualCohsFoldLiteral_acyclicContract31 A h)

#print axioms actualCohsFoldAcyclicDgGenerators31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
