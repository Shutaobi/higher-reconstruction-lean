import HigherReconstruction.DiagonalBRTVTableHomLiftOriginalHZeroSquare31
import HigherReconstruction.DiagonalBRTVActualSYCokerDGRouteNormalization31

/-! A genuine direct dg quasi-equivalence between the two specific
Hom-lifted, originally small endpoints gives their unlifted Coker
route. A normalization on that same lifted dg arrow descends on all
literal ordinary arrows through the exact H⁰ square. Neither datum
is constructed from object matches, from a large Word span, or from
a mere H⁰ equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita TableHomLift31
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4700

variable (G : QuasiEquivalence
  (liftHomCategory31 (ordinary F).model)
  (liftHomCategory31 (actualSYReferenceSingularity31 k (R:=R)).model))

def actualSYCokerDGRouteOfDirectLifted31 : actualSYCokerDGRoute31 k F R :=
  .forward (downLiftedQuasiEquivalence31 G)

def actualSYCokerDGRoute_normalizationOfDirectLifted31
    (h : liftOriginalHZeroFunctor31 (ordinary F).model.dg ⋙ G.originalHZeroEquiv31.functor ≅
      actualSYReferenceLiteralCokerFunctor31 k s a ⋙
        liftOriginalHZeroFunctor31 (actualSYReferenceSingularity31 k (R:=R)).model.dg) :
    actualSYCokerDGRouteNormalization31 k s a (actualSYCokerDGRouteOfDirectLifted31 k G) :=
  downLiftedOriginalHZeroNatIso31 _ _ _
    (downLiftedQuasiEquivalence_originalHZeroSquare31 G ≪≫ h)

#print axioms actualSYCokerDGRouteOfDirectLifted31
#print axioms actualSYCokerDGRoute_normalizationOfDirectLifted31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
