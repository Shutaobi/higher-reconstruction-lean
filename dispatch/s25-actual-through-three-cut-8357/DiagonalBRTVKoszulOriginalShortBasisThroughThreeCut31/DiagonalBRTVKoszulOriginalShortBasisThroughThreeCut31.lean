import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperator31

/-! The literal initial through-three truncation of the original 8058
word map and operation. All inputs are the same finite-support words. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))

def originalShortBasisOpsThroughThree31 (w : List (Sigma (J I))) : Letters k (Sigma (J I)) :=
  if w.length < 4 then originalShortBasisOpsThroughFour31 A w else 0

def originalShortBasisNativeCellThroughThree31 (w : List (Sigma (J I))) : (X).T :=
  if w.length < 4 then originalShortBasisNativeCellThroughFour31 A w else 0

def originalShortBasisWordMapThroughThree31 : Words k (Sigma (J I)) →ₗ[k] (X).T :=
  Finsupp.linearCombination k fun i => originalShortBasisNativeCellThroughThree31 A (FreeMonoid.toList i)

theorem originalShortBasisWordMapThroughThree_read31 (w : List (Sigma (J I))) :
    originalShortBasisWordMapThroughThree31 A (word w) = originalShortBasisNativeCellThroughThree31 A w :=
  (Finsupp.linearCombination_single
    (v := fun i : FreeMonoid (Sigma (J I)) =>
      originalShortBasisNativeCellThroughThree31 A (FreeMonoid.toList i))
    k 1 (FreeMonoid.ofList w)).trans (one_smul _ _)

theorem originalShortBasisOpsThroughThree_before31 (w : List (Sigma (J I))) (h : w.length < 4) :
    originalShortBasisOpsThroughThree31 A w = originalShortBasisOpsThroughFour31 A w := by
  rw [originalShortBasisOpsThroughThree31,if_pos h]

theorem originalShortBasisOpsThroughThree_after31 (w : List (Sigma (J I))) (h : 4 ≤ w.length) :
    originalShortBasisOpsThroughThree31 A w = 0 := by
  rw [originalShortBasisOpsThroughThree31,if_neg (Nat.not_lt.mpr h)]

theorem originalShortBasisWordMapThroughThree_before31 (w : List (Sigma (J I))) (h : w.length < 4) :
    originalShortBasisWordMapThroughThree31 A (word w) =
      originalShortBasisWordMapThroughFour31 A (word w) := by
  rw [originalShortBasisWordMapThroughThree_read31,originalShortBasisNativeCellThroughThree31,
    if_pos h,originalShortBasisWordMap_read31]

theorem originalShortBasisWordMapThroughThree_after31 (w : List (Sigma (J I))) (h : 4 ≤ w.length) :
    originalShortBasisWordMapThroughThree31 A (word w) = 0 := by
  rw [originalShortBasisWordMapThroughThree_read31,originalShortBasisNativeCellThroughThree31,
    if_neg (Nat.not_lt.mpr h)]

#print axioms originalShortBasisOpsThroughThree31
#print axioms originalShortBasisWordMapThroughThree31
#print axioms originalShortBasisOpsThroughThree_before31
#print axioms originalShortBasisOpsThroughThree_after31
#print axioms originalShortBasisWordMapThroughThree_before31
#print axioms originalShortBasisWordMapThroughThree_after31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
