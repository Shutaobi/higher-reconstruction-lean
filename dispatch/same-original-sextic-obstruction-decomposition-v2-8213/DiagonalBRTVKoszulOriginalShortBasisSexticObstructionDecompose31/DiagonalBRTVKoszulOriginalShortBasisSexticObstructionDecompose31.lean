import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordOperatorThroughFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferCurvedBianchi31
import HigherReconstruction.HHBarDGCore

/-! The next obstruction, on one actual six-letter word after the
original quintic update. It is a signed cochain expression, not a
vanishing or closedness assertion. The empty-end cuts contribute zero. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)
local notation "E₊" => (originalPlusTransferDefect31 X g m₊ F₊)
variable (a d e f y z : Sigma (J I))
local notation "w" => ([a,d,e,f,y,z] : List (Sigma (J I)))
local notation "cutList₆" =>
  ([([a], [d,e,f,y,z]), ([a,d], [e,f,y,z]), ([a,d,e], [f,y,z]),
    ([a,d,e,f], [y,z]), ([a,d,e,f,y], [z])] :
      List (List (Sigma (J I)) × List (Sigma (J I))))
local notation "cutTerm" =>
  (fun x : List (Sigma (J I)) × List (Sigma (J I)) =>
    koszulSign k (degree g (Prod.fst x)) • (F₊ (word (Prod.fst x)) * F₊ (word (Prod.snd x))))

theorem originalShortBasisSexticObstruction_decompose31 :
    E₊ (word w) = (List.map cutTerm cutList₆).sum - F₊ (insertionBar g m₊ (word w)) := by
  have absent : F₊ (word w) = 0 :=
    (originalShortBasisWordMapThroughFive_off31 A w (by simp)).trans
      (originalShortBasisWordMap_read31 A w)
  have nil : F₊ (word ([] : List (Sigma (J I)))) = 0 :=
    (originalShortBasisWordMapThroughFive_off31 A [] (by simp)).trans
      (originalShortBasisWordMap_read31 A [])
  have cutRead : splits w =
      [([],w), ([a],[d,e,f,y,z]), ([a,d],[e,f,y,z]), ([a,d,e],[f,y,z]),
        ([a,d,e,f],[y,z]), ([a,d,e,f,y],[z]), (w,[])] := rfl
  have q : DGSide.quadratic g F₊ (word w) = (List.map cutTerm cutList₆).sum := by
    rw [DGSide.quadratic_word, cutRead]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      nil, zero_mul, mul_zero, smul_zero, zero_add, add_zero]
  calc
    _ = DGSide.quadratic g F₊ (word w) - F₊ (insertionBar g m₊ (word w)) := by
      simp only [originalPlusTransferDefect31, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, absent, map_zero, zero_add]
    _ = _ := by rw [q]

#print axioms originalShortBasisSexticObstruction_decompose31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
