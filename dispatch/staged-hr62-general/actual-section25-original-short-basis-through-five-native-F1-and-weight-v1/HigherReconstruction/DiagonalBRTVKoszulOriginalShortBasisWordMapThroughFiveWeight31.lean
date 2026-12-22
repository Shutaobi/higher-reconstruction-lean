import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperatorThroughFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordWeight31

/-! Native integer weight of the actual corrected Taylor map. Its new
five-letter value is precisely the already chosen native put in weight
degree(w)+1, while other rows agree with the old actual cutoff. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarDesuspension
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)

theorem originalShortBasisWordMapThroughFive_quinticRead31 (a d e f y : Sigma (J I)) :
    F₊ (word [a,d,e,f,y]) =
      Assemble.put Z (degree g [a,d,e,f,y]+1) (originalShortF5BasisCochain31 A a d e f y) := by
  have old : F (word [a,d,e,f,y]) = 0 := originalShortBasisWordMap_read31 A [a,d,e,f,y]
  simpa only [old, sub_zero] using originalShortBasisWordMapThroughFive_delta31 A a d e f y

theorem originalShortBasisWordMapThroughFive_weight31 :
    HigherReconstruction.HHPrimitive.COS.Back.Weight X g 1 F₊ := by
  intro w
  by_cases len : w.length = 5
  · match w with
    | [] => simp at len
    | [_] => simp at len
    | [_,_] => simp at len
    | [_,_,_] => simp at len
    | [_,_,_,_] => simp at len
    | [a,d,e,f,y] =>
      exact ⟨originalShortF5BasisCochain31 A a d e f y,
        (originalShortBasisWordMapThroughFive_quinticRead31 A a d e f y).symm⟩
    | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      change rest.length + 1 + 1 + 1 + 1 + 1 + 1 = 5 at len
      omega
  · rw [originalShortBasisWordMapThroughFive_off31 A w len]
    exact originalShortBasisWordMap_weight31 A w

#print axioms originalShortBasisWordMapThroughFive_quinticRead31
#print axioms originalShortBasisWordMapThroughFive_weight31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
