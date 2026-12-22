import HigherReconstruction.DiagonalBRTVStrictPresentedTaylorGrade31
import HigherReconstruction.DiagonalBRTVStrictPresentedTaylorHighWords31
import HigherReconstruction.DiagonalBRTVStrictPresentedTaylorLow31
import HigherReconstruction.BarNormalizedDefect

/-! The real strict dg map on the two original endpoint frames is a
strict chain coalgebra map. The core input below was computed from
its actual differential, product, and degreewise action. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked HigherReconstruction.BarNormalizedDefect
open HigherReconstruction.Characteristic.K.HExt.Unary
universe u v w w'
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  (f : DiagonalDGA.Morphism (RingHom.id k) D E)
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 125000

theorem strictFrameTaylor_core31 :
    (taylor s).comp (diagonal (U.strictFrameLetters31 V f)).toLinearMap =
      (U.strictFrameLetters31 V f).comp (taylor r) := by
  apply HHBarMap.ext_word
  intro w
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  match w with
  | [] =>
    have e : diagonal (U.strictFrameLetters31 V f) (word ([] : List A)) = word ([] : List B) := by
      rw [word_nil,map_one,word_nil]
    simp only [e,taylor_word,map_zero]
  | [i] => exact U.strictFrameTaylor_coreOne31 V f i
  | [i,j] => exact U.strictFrameTaylor_coreTwo31 V f i j
  | i::j::a::z =>
    have tail : 2 < (i::j::a::z).length := by simp
    have sourceZero : taylor r (word (i::j::a::z)) = 0 :=
      (taylor_word r (i::j::a::z)).trans (U.higher _ tail)
    rw [strictPresented_taylor_diagonal_large31 _ _ V.higher _ tail,sourceZero,map_zero]

theorem strictFrameTaylor_chain31 :
    (insertionBar h s).comp (diagonal (U.strictFrameLetters31 V f)).toLinearMap =
      (diagonal (U.strictFrameLetters31 V f)).toLinearMap.comp (insertionBar g r) := by
  rw [← Taylor.diagonal_expand]
  apply (corestrict_defect_iff _ _ _ (U.strictFrameTaylor_grade31 V f)
    (insertion_odd _ _) (insertion_odd _ _)).mp
  rw [defect,Taylor.diagonal_expand,LinearMap.comp_sub,← LinearMap.comp_assoc,
    corestrict_insertion,← LinearMap.comp_assoc,corestrict_diagonal,
    LinearMap.comp_assoc,corestrict_insertion,U.strictFrameTaylor_core31 V f,sub_self]

#print axioms strictFrameTaylor_core31
#print axioms strictFrameTaylor_chain31
end HigherReconstruction.Characteristic.Unfold.Presented
