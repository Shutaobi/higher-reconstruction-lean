import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisQuinticDefectCochain31

/-! A single actual candidate through five: add the two prescribed SDR
rows on five-letter basis words and nowhere else. No closedness of
the obstruction or square condition is used in forming this operator. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarDesuspension
open scoped Classical

def originalQuinticOnly31 {L V : Type} [Zero V] (row : L → L → L → L → L → V) : List L → V
  | [a,d,e,f,y] => row a d e f y
  | _ => 0

theorem originalQuinticOnly_off31 {L V : Type} [Zero V] (row : L → L → L → L → L → V)
    (v : List L) (h : v.length ≠ 5) : originalQuinticOnly31 row v = 0 := by
  match v with
  | [] => rfl
  | [_] => rfl
  | [_,_] => rfl
  | [_,_,_] => rfl
  | [_,_,_,_] => rfl
  | [_,_,_,_,_] => exact (h rfl).elim
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (Assemble.dg (HExt.model b false))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "g" => (susp (J I))

def originalShortBasisQuinticNativeRow31 (a d e f y : Sigma (J I)) : (X).T :=
  Assemble.put Z (degree g [a,d,e,f,y]+1) (originalShortF5BasisCochain31 A a d e f y)

def originalShortBasisQuinticNativeDelta31 : Words k (Sigma (J I)) →ₗ[k] (X).T :=
  Finsupp.linearCombination k fun i =>
    originalQuinticOnly31 (originalShortBasisQuinticNativeRow31 A) (FreeMonoid.toList i)

theorem originalShortBasisQuinticNativeDelta_read31 (v : List (Sigma (J I))) :
    originalShortBasisQuinticNativeDelta31 A (word v) =
      originalQuinticOnly31 (originalShortBasisQuinticNativeRow31 A) v :=
  (Finsupp.linearCombination_single
    (v := fun i : FreeMonoid (Sigma (J I)) =>
      originalQuinticOnly31 (originalShortBasisQuinticNativeRow31 A) (FreeMonoid.toList i))
    k 1 (FreeMonoid.ofList v)).trans (one_smul _ _)

def originalShortBasisOpsThroughFive31 : List (Sigma (J I)) → Letters k (Sigma (J I)) :=
  m + originalQuinticOnly31 (originalShortM5BasisRow31 A)

def originalShortBasisWordMapThroughFive31 : Words k (Sigma (J I)) →ₗ[k] (X).T :=
  F + originalShortBasisQuinticNativeDelta31 A

local notation "m₊" => (originalShortBasisOpsThroughFive31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)

theorem originalShortBasisOpsThroughFive_off31 (v : List (Sigma (J I))) (h : v.length ≠ 5) :
    m₊ v = m v := by
  change m v + originalQuinticOnly31 (originalShortM5BasisRow31 A) v = m v
  rw [originalQuinticOnly_off31 _ v h,add_zero]

theorem originalShortBasisWordMapThroughFive_off31 (v : List (Sigma (J I)))
    (h : v.length ≠ 5) : F₊ (word v) = F (word v) := by
  change F (word v) + originalShortBasisQuinticNativeDelta31 A (word v) = F (word v)
  rw [originalShortBasisQuinticNativeDelta_read31 A,originalQuinticOnly_off31 _ v h,add_zero]

theorem originalShortBasisOpsThroughFive_delta31 (a d e f y : Sigma (J I)) :
    m₊ [a,d,e,f,y] - m [a,d,e,f,y] = originalShortM5BasisRow31 A a d e f y := by
  change m [a,d,e,f,y] + originalShortM5BasisRow31 A a d e f y - m [a,d,e,f,y] = _
  abel

theorem originalShortBasisWordMapThroughFive_delta31 (a d e f y : Sigma (J I)) :
    F₊ (word [a,d,e,f,y]) - F (word [a,d,e,f,y]) =
      Assemble.put Z (degree g [a,d,e,f,y]+1) (originalShortF5BasisCochain31 A a d e f y) := by
  change F (word [a,d,e,f,y]) + originalShortBasisQuinticNativeDelta31 A (word [a,d,e,f,y]) -
    F (word [a,d,e,f,y]) = _
  rw [originalShortBasisQuinticNativeDelta_read31 A]
  change F (word [a,d,e,f,y]) + originalShortBasisQuinticNativeRow31 A a d e f y -
    F (word [a,d,e,f,y]) = originalShortBasisQuinticNativeRow31 A a d e f y
  abel

#print axioms originalQuinticOnly_off31
#print axioms originalShortBasisQuinticNativeDelta_read31
#print axioms originalShortBasisOpsThroughFive_off31
#print axioms originalShortBasisWordMapThroughFive_off31
#print axioms originalShortBasisOpsThroughFive_delta31
#print axioms originalShortBasisWordMapThroughFive_delta31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
