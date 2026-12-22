import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarDerivation21
import HigherReconstruction.DiagonalBRTVLiteralCOSUpperMatrixMap21

/-! Apply the actual relative quotient projection to each entry of the
same raw upper triangular map. The source is still the original raw
free algebra, and this module has no relation-stability premise. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeProjectedRawUpper21 (m : Ops K S.labels.Label) :
    RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₐ[K] CosUpper21 K (RelativeNormalBlockAlgebra21 S K) :=
  (cosUpperMap21 (relativeNormalBlockMk21 S K)).comp (rawCobUpperEval21 (relativeRawOps21 S m))

theorem relativeProjectedRawUpper_left21 (m : Ops K S.labels.Label)
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    cosUpperLeft21 K _ (relativeProjectedRawUpper21 S K m x) =
      relativeNormalBlockMk21 S K (rawCobParity21 K (relativeRawDegreeIndex21 S) x) := by
  calc
    _ = relativeNormalBlockMk21 S K (cosUpperLeft21 K _ (rawCobUpperEval21 (relativeRawOps21 S m) x)) :=
      cosUpperMap_val21 (relativeNormalBlockMk21 S K) (rawCobUpperEval21 (relativeRawOps21 S m) x) 0 0
    _ = _ := congrArg (fun z => relativeNormalBlockMk21 S K z)
      (congrArg (fun f : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₐ[K]
        RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) => f x)
          (rawCobUpper_left21 (relativeRawOps21 S m)))

theorem relativeProjectedRawUpper_right21 (m : Ops K S.labels.Label)
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    cosUpperRight21 K _ (relativeProjectedRawUpper21 S K m x) = relativeNormalBlockMk21 S K x := by
  calc
    _ = relativeNormalBlockMk21 S K (cosUpperRight21 K _ (rawCobUpperEval21 (relativeRawOps21 S m) x)) :=
      cosUpperMap_val21 (relativeNormalBlockMk21 S K) (rawCobUpperEval21 (relativeRawOps21 S m) x) 1 1
    _ = _ := congrArg (fun z => relativeNormalBlockMk21 S K z)
      (congrArg (fun f : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) →ₐ[K]
        RawBlockAlgebra21 K (relativeRawDegreeIndex21 S) => f x)
          (rawCobUpper_right21 (relativeRawOps21 S m)))

theorem relativeProjectedRawUpper_off21 (m : Ops K S.labels.Label)
    (x : RawBlockAlgebra21 K (relativeRawDegreeIndex21 S)) :
    cosUpperOff21 K _ (relativeProjectedRawUpper21 S K m x) =
      relativeNormalBlockMk21 S K (rawCobDifferential21 (relativeRawOps21 S m) x) :=
  cosUpperMap_val21 (relativeNormalBlockMk21 S K) (rawCobUpperEval21 (relativeRawOps21 S m) x) 0 1

#print axioms relativeProjectedRawUpper_left21
#print axioms relativeProjectedRawUpper_right21
#print axioms relativeProjectedRawUpper_off21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
