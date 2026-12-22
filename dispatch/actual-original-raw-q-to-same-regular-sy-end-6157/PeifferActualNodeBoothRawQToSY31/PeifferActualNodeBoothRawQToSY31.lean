import HigherReconstruction.PeifferActualNodeBoothRawCoeff31
import HigherReconstruction.PeifferActualNodeBoothRegularH31
import HigherReconstruction.PeifferBoothFullEvalStrictGenRead31

/-! The literal full signed Q has a native strict arrow to the actual
regular-column endomorphism algebra in full SY. This does not identify
the arrow with the one through the original relative source, nor show
a comparison on cohomology. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open Characteristic.K.HExt.Polar.BRTV
open FiniteQuotient.Standard PeifferBar.Adjoined HHPrimitive.COS HHBarMap.DGSide
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

abbrev actualNodeBoothRawQWords31 := (C (ground k).R (ground k).G).data k

def actualNodeBoothRawH31 : (actualNodeBoothRawTarget31 k).T :=
  actualNodeBoothRawIn31 k (-1) (actualNodeBoothRegularH31 k)

private theorem actualNodeBoothRawCoeff_e_read31 :
    actualNodeBoothRawCoeff31 k (actualNodeBoothRawQWords31 k).e =
      actualNodeBoothRawIn31 k 0 (actualNodeBoothCutThetaE31 k).val := rfl

theorem actualNodeBoothRawH_grade31 :
    actualNodeBoothRawH31 k ∈ (actualNodeBoothRawTarget31 k).W (-1) :=
  actualTableRawEndIn_grade31 (actualNodeBoothSYTable31 k) (actualNodeBoothRegularColumnStalk31 k)
    (-1) (actualNodeBoothRegularH31 k)

theorem actualNodeBoothRawH_d31 :
    (actualNodeBoothRawTarget31 k).d (actualNodeBoothRawH31 k) =
      actualNodeBoothRawCoeff31 k (actualNodeBoothRawQWords31 k).e :=
  (actualTableRawEndIn_d31 (actualNodeBoothSYTable31 k) (actualNodeBoothRegularColumnStalk31 k)
    (-1) (actualNodeBoothRegularH31 k)).trans
    ((congrArg (actualNodeBoothRawIn31 k 0) (actualNodeBoothRegularH_d31 k)).trans
      (actualNodeBoothRawCoeff_e_read31 k).symm)

theorem actualNodeBoothRawH_eh31 :
    actualNodeBoothRawCoeff31 k (actualNodeBoothRawQWords31 k).e * actualNodeBoothRawH31 k =
      actualNodeBoothRawH31 k := by
  rw [actualNodeBoothRawCoeff_e_read31]
  exact (actualTableRawEndIn_mul31 (actualNodeBoothSYTable31 k) (actualNodeBoothRegularColumnStalk31 k)
    (zero_add (-1)) (actualNodeBoothCutThetaE31 k).val (actualNodeBoothRegularH31 k)).trans
      (congrArg (actualNodeBoothRawIn31 k (-1)) (actualNodeBoothRegularH_eh31 k))

theorem actualNodeBoothRawH_he31 :
    actualNodeBoothRawH31 k * actualNodeBoothRawCoeff31 k (actualNodeBoothRawQWords31 k).e =
      actualNodeBoothRawH31 k := by
  rw [actualNodeBoothRawCoeff_e_read31]
  exact (actualTableRawEndIn_mul31 (actualNodeBoothSYTable31 k) (actualNodeBoothRegularColumnStalk31 k)
    (add_zero (-1)) (actualNodeBoothRegularH31 k) (actualNodeBoothCutThetaE31 k).val).trans
      (congrArg (actualNodeBoothRawIn31 k (-1)) (actualNodeBoothRegularH_he31 k))

def actualNodeBoothRawQToSY31 :
    StrictDG (PeifferBar.Adjoined.full (actualNodeBoothRawQWords31 k)).W
      (PeifferBar.Adjoined.full (actualNodeBoothRawQWords31 k)).d
      (actualNodeBoothRawTarget31 k).W (actualNodeBoothRawTarget31 k).d :=
  boothFullEvalStrict31 (actualNodeBoothRawQWords31 k) (actualNodeBoothRawTarget31 k)
    (actualNodeBoothRawCoeff31 k) (actualNodeBoothRawH31 k)
    (actualNodeBoothRawH_eh31 k) (actualNodeBoothRawH_he31 k)
    (actualNodeBoothRawCoeff_grade31 k) (actualNodeBoothRawCoeff_d31 k)
    (actualNodeBoothRawH_grade31 k) (actualNodeBoothRawH_d31 k)

theorem actualNodeBoothRawQToSY_coeff31 (a : ActualNodeBoothLambda31 k) :
    (actualNodeBoothRawQToSY31 k).alg ((actualNodeBoothRawQWords31 k).i a) =
      actualNodeBoothRawCoeff31 k a :=
  (actualNodeBoothRawQWords31 k).eval_i (actualNodeBoothRawCoeff31 k) (actualNodeBoothRawH31 k)
    (actualNodeBoothRawH_eh31 k) (actualNodeBoothRawH_he31 k) a

theorem actualNodeBoothRawQToSY_h31 :
    (actualNodeBoothRawQToSY31 k).alg (actualNodeBoothRawQWords31 k).hc = actualNodeBoothRawH31 k :=
  (actualNodeBoothRawQWords31 k).eval_hc (actualNodeBoothRawCoeff31 k) (actualNodeBoothRawH31 k)
    (actualNodeBoothRawH_eh31 k) (actualNodeBoothRawH_he31 k)

#print axioms actualNodeBoothRawH_d31
#print axioms actualNodeBoothRawH_eh31
#print axioms actualNodeBoothRawH_he31
#print axioms actualNodeBoothRawQToSY31
#print axioms actualNodeBoothRawQToSY_coeff31
#print axioms actualNodeBoothRawQToSY_h31
end HigherReconstruction.ResidueDual.Node
