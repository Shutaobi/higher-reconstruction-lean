import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermFoldClosedNaturality31
import HigherReconstruction.DiagonalBRTVOriginalStrictHZeroReadbackArrowSquare31

/-! Take the class of the already checked exact closed two-term
square. Pin each cohomology arrow before comparing the composites. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
open SYStalk.OmegaCup31 (actualArrowSquare31)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4300

abbrev twoTermFoldHZeroTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg

abbrev literalTwoTermFoldHZeroSource31 (Q : Z2.Label F) :
    Table.OriginalHZeroObj31 (twoTermFoldHZeroTable31 F) :=
  ⟨literalTwoTermFoldSourceLabel31 Q⟩

abbrev literalTwoTermFoldHZeroTarget31 (Q : Z2.Label F) :
    Table.OriginalHZeroObj31 (twoTermFoldHZeroTable31 F) := ⟨Q⟩

def literalTwoTermFoldHZeroMap31 {Q T : Z2.Label F}
    (x : (twoTermFoldHZeroTable31 F).ZMap Q T 0) :
    literalTwoTermFoldHZeroSource31 Q ⟶ literalTwoTermFoldHZeroSource31 T :=
  Table.degreeZero (literalTwoTermFoldClosed31 x)

def literalTwoTermOriginalHZeroMap31 {Q T : Z2.Label F}
    (x : (twoTermFoldHZeroTable31 F).ZMap Q T 0) :
    literalTwoTermFoldHZeroTarget31 Q ⟶ literalTwoTermFoldHZeroTarget31 T :=
  Table.degreeZero x

def literalTwoTermFoldHZeroCompare31 (Q : Z2.Label F) :
    literalTwoTermFoldHZeroSource31 Q ⟶ literalTwoTermFoldHZeroTarget31 Q :=
  Table.degreeZero (literalTwoTermFoldCompareClosed31 Q)

theorem literalTwoTermFoldHZeroCompare_hom31 (Q : Z2.Label F) :
    (literalTwoTermCohsFoldHZeroIso31 Q).hom = literalTwoTermFoldHZeroCompare31 Q :=
  Z2.shapeParityLiteralHZeroIso_hom31 (algebraMap k (P k I)) (literalTwoTermCohsFoldFactorEquiv31 Q)

theorem literalTwoTermFoldHZeroIso_naturality31 {Q T : Z2.Label F}
    (x : (twoTermFoldHZeroTable31 F).ZMap Q T 0) :
    actualArrowSquare31 (D:=Table.OriginalHZeroObj31 (twoTermFoldHZeroTable31 F))
      (literalTwoTermFoldHZeroMap31 x) (literalTwoTermFoldHZeroCompare31 Q)
      (literalTwoTermFoldHZeroCompare31 T) (literalTwoTermOriginalHZeroMap31 x) :=
  Table.originalHZero_arrowSquare_of_zcomp31 (twoTermFoldHZeroTable31 F)
    (literalTwoTermFoldClosed31 x) x (literalTwoTermFoldCompareClosed31 Q)
    (literalTwoTermFoldCompareClosed31 T) (literalTwoTermFoldClosed_naturality31 x)

#print axioms literalTwoTermFoldHZeroCompare_hom31
#print axioms literalTwoTermFoldHZeroIso_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
