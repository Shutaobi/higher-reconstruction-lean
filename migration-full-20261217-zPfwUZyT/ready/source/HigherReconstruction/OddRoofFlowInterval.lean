import HigherReconstruction.OddRoofFlowContact
/-! Explicit reference boundary. The vertex identity means
Dolgushev–Rogers (2.14) itself. For a one-simplex the necessary
input is (2.14) AFTER the tensor and Taylor extension of
(2.20)–(2.22), with both components in the completed polynomial
forms. DR214 in the earlier files was the latter, stronger statement.
This file leaves those files unchanged. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}


def DR214Vertex (P : Palette k I) (o : Weight.Labels I) (W : ℕ) : Prop :=
  Weight.Filtered k o W → FilteredLie P .even (W:ℤ) →
  ∀ (T : Series P W), T.DG o → ∀ x : LP k I, x ∈ Weight.Pos k I W 1 →
    Reaches P .even (W:ℤ) 2
      (fun n => (Nat.factorial n:k)⁻¹ •
        T.U ((2,(2:k)⁻¹ • Weight.br o 1 1 x x)::List.replicate n (1,x)))
      (curvature P .even (T.star x))

def DR222Interval (P : Palette k I) (o : Weight.Labels I) (W : ℕ) : Prop :=
  Weight.Filtered k o W → FilteredLie P .even (W:ℤ) →
  ∀ (T : Series P W), T.DG o → ∀ a b, Weight.Stream W 1 a → Weight.Stream W 0 b →
    ∀ t : ℕ,
      Reaches P .even (W:ℤ) 2 (T.marked 2 a (residual o a) t)
        (dAt P .even 1 (T.alpha a t) +
          (2:k)⁻¹ • convBr P .even 1 1 (T.alpha a) (T.alpha a) t) ∧
      Reaches P .even (W:ℤ) 1
        (fun n => T.marked 1 a (velocity o a b) t n + T.mixed a b (residual o a) t n)
        (((t:k)+1) • T.alpha a (t+1) -
          (dAt P .even 0 (T.beta a b t) +
            convBr P .even 1 0 (T.alpha a) (T.beta a b) t))

theorem DR222Interval.legacy (e : DR222Interval P o W) : DR214 P o W := e

theorem DR222Interval.vertex (e : DR222Interval P o W) : DR214Vertex P o W := by
  intro l h T g x hx
  let a := Weight.constant x
  let b := Weight.constant (0 : LP k I)
  have ha : Weight.Stream W 1 a := Weight.stream_iff.mpr (Weight.stationary hx)
  have hb : Weight.Stream W 0 b :=
    Weight.stream_iff.mpr (Weight.stationary (Submodule.zero_mem _))
  have m : T.marked 2 a (residual o a) 0 = fun n =>
      (Nat.factorial n:k)⁻¹ •
        T.U ((2,(2:k)⁻¹ • Weight.br o 1 1 x x)::List.replicate n (1,x)) := by
    funext n
    simp [Series.marked,Series.expand_start,residual,a,Weight.constant]
  have t := (e l h T g a b ha hb 0).1
  rw [m] at t
  simpa [curvature,convBr,Series.start,a,Weight.constant] using t

theorem Series.takes_vertex (T : Series P W) (e : DR214Vertex P o W) (g : T.DG o)
    {x : LP k I} (h : Weight.Point o W x) : MC P .even (W:ℤ) (T.star x) := by
  obtain ⟨hp,hc⟩ := (Weight.point_iff o _).mp h
  refine ⟨T.star_positive hp,zero_limit (e (Weight.actual k o W) (filtered_lie P _ _) T g x hp) ?_⟩
  intro n
  have ht := T.slot_zero [] (List.replicate n (1,x)) 2
  rw [List.nil_append] at ht
  rw [hc,ht,smul_zero]

#print axioms DR222Interval.legacy
#print axioms DR222Interval.vertex
#print axioms Series.takes_vertex
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
