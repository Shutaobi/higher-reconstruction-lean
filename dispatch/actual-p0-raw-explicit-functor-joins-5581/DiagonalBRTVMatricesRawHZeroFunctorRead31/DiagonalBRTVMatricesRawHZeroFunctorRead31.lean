import HigherReconstruction.DiagonalBRTVQuotientModel
import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! Read the fixed raw leg at the functor level, where the ordinary
matrices presentation is still an abstract datum. Do not elaborate
a raw H⁰ map by expanding one dependent concrete chart's endpoints. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Matrices
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I} (M : Matrices F)

theorem raw_originalHZeroFunctor31 (h : Table.Karoubi.closed (free F).dg) :
    (M.raw h).originalHZeroEquiv31.functor = M.includeFree.originalHZeroFunctor31 :=
  QuasiEquivalence.originalHZeroEquiv31_functor
    (Table.Karoubi.equivalence M.includeFree h M.dense)

#print axioms raw_originalHZeroFunctor31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Matrices
end
