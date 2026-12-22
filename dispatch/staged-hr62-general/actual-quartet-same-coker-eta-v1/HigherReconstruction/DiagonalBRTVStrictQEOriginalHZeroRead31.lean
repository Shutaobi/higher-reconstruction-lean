import HigherReconstruction.DiagonalBRTVStrictConeFunctorHZeroEquivAllGrades31
import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! The actual H⁰ map of the QE built from a strict dg map is
that same strict map on classes (not a chosen equivalence with
the right object labels only). -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open CategoryTheory
open TableHomLift31 (strictConeFunctorHZero31)
universe u v w
variable {k : Type u} [Field k] {S T : Type w}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,w} k T} {G : S → T}

theorem StrictConeFunctor31.originalHZeroEquiv_functor_eq31 (f : StrictConeFunctor31 L M G)
    (hs : L.Shifts) (h : (strictConeFunctorHZero31 f).IsEquivalence) :
    (f.quasiEquivalence_of_HZeroEquiv31 hs h).originalHZeroEquiv31.functor = strictConeFunctorHZero31 f :=
  rfl

#print axioms StrictConeFunctor31.originalHZeroEquiv_functor_eq31
end HigherReconstruction.PointRecovery.Morita.Table
end
