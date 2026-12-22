import HigherReconstruction.DiagonalBRTVRouteHZeroInverseOfEta21
import HigherReconstruction.DiagonalBRTVConstructedProjectiveQuartetInputs31
import HigherReconstruction.DiagonalBRTVCanonicalSigmaPrintedOnPerfectOfReferenceBRTV31

/-! The same 5485 original inverse route and exact inverse Coker law.
The forward η is supplied by that quartet, not a new hypothesis. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] [IsLocalRing R]
variable {F : P k I} {s : Fibre k R F}

abbrev cokerRoute21 (p : ConstructedProjectiveQuartetInputs31 s) (a : Affine F) :
    Route (ordinary F).model (actualSYReferenceSingularity31 k (R:=R)).model :=
  actualConstructedProjectiveCokerSmallRoute31
    s p.Q a p.drinfeld p.lifting p.allPerfect p.cw p.d p.cardEq p.cover p.onto

abbrev syRoute21 (p : ConstructedProjectiveQuartetInputs31 s) (a : Affine F) :
    actualSYBRTVInverseDGRoute31 k F R :=
  actualConstructedProjectiveSYSmallRoute31
    s p.Q a p.drinfeld p.lifting p.allPerfect p.cw p.d p.cardEq p.cover p.onto

theorem syInverseHZero_read21 (p : ConstructedProjectiveQuartetInputs31 s) (a : Affine F) :
    (p.syRoute21 a).originalHZeroEquiv31.functor =
      (p.cokerRoute21 a).originalHZeroEquiv31.inverse :=
  (p.cokerRoute21 a).originalHZeroSymmFunctor_eq21

def inverseCokerLaw21 (p : ConstructedProjectiveQuartetInputs31 s) (a : Affine F) :
    actualSYBRTVInverseCokerLaw31 k s a (p.syRoute21 a) := by
  let η : (p.cokerRoute21 a).originalHZeroEquiv31.functor ≅
      actualSYReferenceLiteralCokerFunctor31 k s a :=
    actualConstructedProjectiveCokerNormalization31
      s p.Q a p.drinfeld p.lifting p.allPerfect p.cw p.d p.cardEq p.cover p.onto
  exact (p.cokerRoute21 a).originalHZeroInverseOfEta21 _ η

theorem cokerIsEquivalence21 (p : ConstructedProjectiveQuartetInputs31 s) (a : Affine F) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence :=
  actualConstructedProjectiveCokerIsEquivalence31
    s p.Q a p.drinfeld p.lifting p.allPerfect p.cw p.d p.cardEq p.cover p.onto

#print axioms syInverseHZero_read21
#print axioms inverseCokerLaw21
#print axioms cokerIsEquivalence21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.ConstructedProjectiveQuartetInputs31
end
