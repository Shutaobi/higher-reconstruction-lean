import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermFoldClosedNaturality31
import HigherReconstruction.DiagonalBRTVOriginalClosedProductSquare31

/-! Package the exact two-term naturality on closed matrices once, so
the ordinary square is obtained by the projections of this single
value rather than four separately elaborated literal arrows. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4300

abbrev twoTermFoldHZeroTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg

def literalTwoTermFoldClosedProductSquare31 {Q T : Z2.Label F}
    (x : (twoTermFoldHZeroTable31 F).ZMap Q T 0) :
    Table.OriginalClosedProductSquare31 (twoTermFoldHZeroTable31 F)
      (literalTwoTermFoldSourceLabel31 Q) (literalTwoTermFoldSourceLabel31 T) Q T :=
  ⟨literalTwoTermFoldClosed31 x,x,literalTwoTermFoldCompareClosed31 Q,
    literalTwoTermFoldCompareClosed31 T,literalTwoTermFoldClosed_naturality31 x⟩

theorem literalTwoTermFoldHZeroCompare_hom31 (Q : Z2.Label F) :
    (literalTwoTermCohsFoldHZeroIso31 Q).hom = Table.degreeZero (literalTwoTermFoldCompareClosed31 Q) :=
  Z2.shapeParityLiteralHZeroIso_hom31 (algebraMap k (P k I)) (literalTwoTermCohsFoldFactorEquiv31 Q)

def literalTwoTermFoldHZeroIso_naturality31 {Q T : Z2.Label F}
    (x : (twoTermFoldHZeroTable31 F).ZMap Q T 0) :=
  (literalTwoTermFoldClosedProductSquare31 x).hZeroSquareWithIso31
    (literalTwoTermCohsFoldHZeroIso31 Q) (literalTwoTermCohsFoldHZeroIso31 T)
    (literalTwoTermFoldHZeroCompare_hom31 Q) (literalTwoTermFoldHZeroCompare_hom31 T)

#print axioms literalTwoTermFoldClosedProductSquare31
#print axioms literalTwoTermFoldHZeroCompare_hom31
#print axioms literalTwoTermFoldHZeroIso_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
