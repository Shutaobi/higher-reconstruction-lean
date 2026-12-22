import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBinaryBasisRows31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortCubicBasisRows31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortQuarticBasisRows31
import HigherReconstruction.LFFlat

/-! The same basis words carry the original m₂,m₃,m₄ and native
F₁,F₂,F₃,F₄, with zero merely a choice of extension past this cutoff.
No Taylor or Minimal structure is required in making this operator. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

def originalShortBasisOpsThroughFour31 : Ops k (Sigma (J I))
  | [a,d] => originalShortM2BasisRow31 A a d
  | [a,d,e] => originalShortM3BasisRow31 A a d e
  | [a,d,e,f] => originalShortM4BasisRow31 A a d e f
  | _ => 0

def originalShortBasisNativeCellThroughFour31 : List (Sigma (J I)) → (X).T
  | [a] => _root_.HigherReconstruction.PointRecovery.Morita.Assemble.put Z a.1 (A.s a.1 (Pi.single a.2 1))
  | [a,d] => _root_.HigherReconstruction.PointRecovery.Morita.Assemble.put Z (a.1+d.1-1) (originalShortF2BasisCochain31 A a d)
  | [a,d,e] => _root_.HigherReconstruction.PointRecovery.Morita.Assemble.put Z (a.1+d.1+e.1-2) (originalShortF3BasisCochain31 A a d e)
  | [a,d,e,f] => _root_.HigherReconstruction.PointRecovery.Morita.Assemble.put Z (originalShortQuarticBasisDegree31 a d e f)
      (originalShortF4BasisCochain31 A a d e f)
  | _ => 0

def originalShortBasisWordMapThroughFour31 : Words k (Sigma (J I)) →ₗ[k] (X).T :=
  Finsupp.linearCombination k fun i =>
    originalShortBasisNativeCellThroughFour31 A (FreeMonoid.toList i)

theorem originalShortBasisWordMap_read31 (l : List (Sigma (J I))) :
    originalShortBasisWordMapThroughFour31 A (word l) =
      originalShortBasisNativeCellThroughFour31 A l :=
  (Finsupp.linearCombination_single
    (v := fun i : FreeMonoid (Sigma (J I)) =>
      originalShortBasisNativeCellThroughFour31 A (FreeMonoid.toList i))
    k 1 (FreeMonoid.ofList l)).trans (one_smul _ _)

def originalShortBasisFlatRowsThroughFour31 : Rows k I (Sigma (J I)) :=
  fun l => Native.flatMap b (originalShortBasisNativeCellThroughFour31 A l)

theorem originalShortBasisWordMap_flat31 (l : List (Sigma (J I))) :
    Native.flatMap b (originalShortBasisWordMapThroughFour31 A (word l)) =
      originalShortBasisFlatRowsThroughFour31 A l :=
  congrArg (Native.flatMap b) (originalShortBasisWordMap_read31 A l)

#print axioms originalShortBasisWordMap_read31
#print axioms originalShortBasisWordMap_flat31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
