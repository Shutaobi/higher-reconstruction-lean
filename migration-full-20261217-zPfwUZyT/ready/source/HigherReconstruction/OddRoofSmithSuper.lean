import HigherReconstruction.OddRoofSmithSupport
/-! The MC vertex already obtained by restriction supplies the full
parity square and strict units, by the explicit collapse of the even
unfolding. No square on the transformed finite model is assumed. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))


section Collapse
omit [CharZero k]
variable {A : Type*} {g : A → ℤ} {m : List A → Letters k A}

theorem collapse_square (p : Parity g g 1 m) (d : Bool)
    (s : (insertionBar (wt d g) (lift d g g 1 m)).comp
        (insertionBar (wt d g) (lift d g g 1 m)) = 0) :
    (insertionBar g m).comp (insertionBar g m) = 0 := by
  apply HHBarMap.ext_word
  intro w
  have e := congrArg (collapse d g) (LinearMap.congr_fun s (word (plain w)))
  rw [LinearMap.comp_apply,p.collapse_insert,p.collapse_insert,collapse_word,cross_plain,
    sign_zero,one_smul,plain_fst,LinearMap.zero_apply,map_zero] at e
  exact e

theorem lift_zero (h : m [] = 0) (d : Bool) :
    lift d g g 1 m [] = 0 := by
  rw [lift,List.map_nil,h,map_zero,smul_zero]

end Collapse

variable (P : Palette k I) (R : Palette k J) (Y : Graph.Network R) {M : ℤ}

theorem transformed_nil : transformed L P R Y [] = 0 := by
  rw [transformed,Unary.Taylor.transfer,word_nil,map_one,← word_nil,taylor_word]
  exact map_zero _

theorem transformed_minimal : P.Minimal (transformed L P R Y) := by
  have e : Unary.Taylor.Minimal P.evenFrame
      (lift false P.g P.g 1 (transformed L P R Y)) := by
    rw [transformed,← finite_graph,← operation_transfer]
    exact Unary.Taylor.transferred P.evenFrame R.evenFrame L (R.to_even Y.minimal)
  constructor
  · intro a
    have t := congrArg forget (e.zero (a,0))
    rw [forget_lift,Unfold.even_sign,one_smul,map_zero] at t
    exact t
  · intro a b
    let N : Graph.Network P := ⟨fun _ => []⟩
    have t := congrArg forget ((e.pair (a,0) (b,0)).trans
      ((P.to_even N.minimal).pair (a,0) (b,0)).symm)
    simp only [forget_lift,Unfold.even_sign,one_smul,List.map_cons,List.map_nil] at t
    exact t.trans (N.minimal.pair a b)

theorem transformed_unit (m : MC P .even M (finitePoint P R Y L))
    (w : List P.S) (n : 3 ≤ w.length) (i : P.u ∈ w) :
    transformed L P R Y w = 0 := by
  have u : (P.u,(0:ℤ)) ∈ plain w := List.mem_map_of_mem (f:=fun a => (a,(0:ℤ))) i
  have e := tail_norm P m.1 (plain w) u
  rw [finitePoint,Pi.sub_apply,LinearRoof.even_binary P _ (by simp [plain];omega),sub_zero] at e
  have t := congrArg forget e
  rw [forget_lift,Unfold.even_sign,one_smul,plain_fst,map_zero] at t
  exact t

theorem transformed_square (m : MC P .even M (finitePoint P R Y L)) :
    (insertionBar P.g (transformed L P R Y)).comp
      (insertionBar P.g (transformed L P R Y)) = 0 := by
  have p := transformed_grade L P R Y
  apply collapse_square p false
  have gu : ArrayGraded (wt false P.g) 1 (lift false P.g P.g 1 (transformed L P R Y)) :=
    fun w a ha => (p.support false w a ha).1
  have e := corrected_square (dg₀ P) (lift_zero (transformed_nil L P R Y) false) gu
  rw [dg₀_m] at e
  exact e.mp m.2

theorem transformed_super (m : MC P .even M (finitePoint P R Y L)) :
    P.Super (Smith.adjust P.g (transformed L P R Y)) :=
  P.super_of_left (transformed_minimal L P R Y) (transformed_grade L P R Y)
    (transformed_square L P R Y m) (transformed_unit L P R Y m) (transformed_lower L P R Y)

#print axioms collapse_square
#print axioms transformed_minimal
#print axioms transformed_unit
#print axioms transformed_square
#print axioms transformed_super
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
