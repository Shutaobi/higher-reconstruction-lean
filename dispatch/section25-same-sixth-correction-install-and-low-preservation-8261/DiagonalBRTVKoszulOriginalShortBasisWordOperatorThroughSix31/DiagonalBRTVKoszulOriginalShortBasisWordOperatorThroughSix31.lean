import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticCorrectionRows31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperatorThroughFive31

/-! Install the exact two new sextic rows into the original through-five
operators. Their differences are supported only on length six; no
closedness or square equation is needed to form these operators. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical

def originalSexticOnly31 {L V : Type} [Zero V]
    (row : L → L → L → L → L → L → V) : List L → V
  | [a,d,e,f,y,z] => row a d e f y z
  | _ => 0

theorem originalSexticOnly_off31 {L V : Type} [Zero V]
    (row : L → L → L → L → L → L → V) (v : List L) (h : v.length ≠ 6) :
    originalSexticOnly31 row v = 0 := by
  match v with
  | [] => rfl
  | [_] => rfl
  | [_,_] => rfl
  | [_,_,_] => rfl
  | [_,_,_,_] => rfl
  | [_,_,_,_,_] => rfl
  | [_,_,_,_,_,_] => exact (h rfl).elim
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)

def originalShortBasisSexticNativeDelta31 : Words k (Sigma (J I)) →ₗ[k] (X).T :=
  Finsupp.linearCombination k fun i =>
    originalSexticOnly31 (originalShortBasisSexticNativeRow31 A) (FreeMonoid.toList i)

theorem originalShortBasisSexticNativeDelta_read31 (v : List (Sigma (J I))) :
    originalShortBasisSexticNativeDelta31 A (word v) =
      originalSexticOnly31 (originalShortBasisSexticNativeRow31 A) v :=
  (Finsupp.linearCombination_single
    (v := fun i : FreeMonoid (Sigma (J I)) =>
      originalSexticOnly31 (originalShortBasisSexticNativeRow31 A) (FreeMonoid.toList i))
    k 1 (FreeMonoid.ofList v)).trans (one_smul _ _)

def originalShortBasisOpsThroughSix31 : List (Sigma (J I)) → Letters k (Sigma (J I)) :=
  m₊ + originalSexticOnly31 (originalShortM6BasisRow31 A)

def originalShortBasisWordMapThroughSix31 : Words k (Sigma (J I)) →ₗ[k] (X).T :=
  F₊ + originalShortBasisSexticNativeDelta31 A

local notation "m₊₊" => (originalShortBasisOpsThroughSix31 A)
local notation "F₊₊" => (originalShortBasisWordMapThroughSix31 A)

theorem originalShortBasisOpsThroughSix_off31 (v : List (Sigma (J I))) (h : v.length ≠ 6) :
    m₊₊ v = m₊ v := by
  change m₊ v + originalSexticOnly31 (originalShortM6BasisRow31 A) v = m₊ v
  rw [originalSexticOnly_off31 _ v h, add_zero]

theorem originalShortBasisWordMapThroughSix_off31 (v : List (Sigma (J I))) (h : v.length ≠ 6) :
    F₊₊ (word v) = F₊ (word v) := by
  change F₊ (word v) + originalShortBasisSexticNativeDelta31 A (word v) = F₊ (word v)
  rw [originalShortBasisSexticNativeDelta_read31 A, originalSexticOnly_off31 _ v h, add_zero]

theorem originalShortBasisOpsThroughSix_delta31 (a d e f y z : Sigma (J I)) :
    m₊₊ [a,d,e,f,y,z] - m₊ [a,d,e,f,y,z] = originalShortM6BasisRow31 A a d e f y z := by
  change m₊ [a,d,e,f,y,z] + originalShortM6BasisRow31 A a d e f y z -
    m₊ [a,d,e,f,y,z] = _
  abel

theorem originalShortBasisWordMapThroughSix_delta31 (a d e f y z : Sigma (J I)) :
    F₊₊ (word [a,d,e,f,y,z]) - F₊ (word [a,d,e,f,y,z]) =
      originalShortBasisSexticNativeRow31 A a d e f y z := by
  change F₊ (word [a,d,e,f,y,z]) + originalShortBasisSexticNativeDelta31 A (word [a,d,e,f,y,z]) -
    F₊ (word [a,d,e,f,y,z]) = _
  rw [originalShortBasisSexticNativeDelta_read31 A]
  change F₊ (word [a,d,e,f,y,z]) + originalShortBasisSexticNativeRow31 A a d e f y z -
    F₊ (word [a,d,e,f,y,z]) = originalShortBasisSexticNativeRow31 A a d e f y z
  abel

theorem originalShortBasisOpsThroughSix_sextic31 (a d e f y z : Sigma (J I)) :
    m₊₊ [a,d,e,f,y,z] = originalShortM6BasisRow31 A a d e f y z := by
  have old : m₊ [a,d,e,f,y,z] = 0 :=
    (originalShortBasisOpsThroughFive_off31 A [a,d,e,f,y,z] (by simp)).trans
      (show m [a,d,e,f,y,z] = 0 from rfl)
  simpa only [old, sub_zero] using originalShortBasisOpsThroughSix_delta31 A a d e f y z

theorem originalShortBasisWordMapThroughSix_sextic31 (a d e f y z : Sigma (J I)) :
    F₊₊ (word [a,d,e,f,y,z]) = originalShortBasisSexticNativeRow31 A a d e f y z := by
  have old : F₊ (word [a,d,e,f,y,z]) = 0 :=
    (originalShortBasisWordMapThroughFive_off31 A [a,d,e,f,y,z] (by simp)).trans
      (originalShortBasisWordMap_read31 A [a,d,e,f,y,z])
  simpa only [old, sub_zero] using originalShortBasisWordMapThroughSix_delta31 A a d e f y z

#print axioms originalSexticOnly_off31
#print axioms originalShortBasisSexticNativeDelta_read31
#print axioms originalShortBasisOpsThroughSix_off31
#print axioms originalShortBasisWordMapThroughSix_off31
#print axioms originalShortBasisOpsThroughSix_delta31
#print axioms originalShortBasisWordMapThroughSix_delta31
#print axioms originalShortBasisOpsThroughSix_sextic31
#print axioms originalShortBasisWordMapThroughSix_sextic31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
