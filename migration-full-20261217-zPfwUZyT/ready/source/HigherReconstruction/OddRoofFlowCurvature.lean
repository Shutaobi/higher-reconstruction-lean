import HigherReconstruction.OddRoofFlowResidual
import HigherReconstruction.OddRoofFlowDG
/-! Exact named external input: Dolgushev–Rogers, arXiv:1407.6735,
Proposition 2.1, equation (2.14), applied to L completed tensor Ω₁.
We specify the off-shell formula, including terms containing an
insertion of the source error. It is not taken as an unconditional
Lean theorem. -/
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


def DR214 (P : Palette k I) (o : Weight.Labels I) (W : ℕ) : Prop :=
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

theorem zero_limit {p : ℤ} {f : ℕ → Arrays P} {v : Arrays P}
    (h : Reaches P .even (W:ℤ) p f v) (e : ∀ n, f n = 0) : v = 0 := by
  apply reaches_unique P h
  intro m
  refine ⟨0,fun n _ => ?_⟩
  simp [e]

namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


theorem transport (ext : DR214 P o W) (g : T.DG o)
    (ha : Weight.Stream W 1 a) (hb : Weight.Stream W 0 b)
    (hc : residual o a = 0) (he : velocity o a b = 0) (t : ℕ) :
    dAt P .even 1 (T.alpha a t) +
      (2:k)⁻¹ • convBr P .even 1 1 (T.alpha a) (T.alpha a) t = 0 ∧
    ((t:k)+1) • T.alpha a (t+1) =
      dAt P .even 0 (T.beta a b t) + convBr P .even 1 0 (T.alpha a) (T.beta a b) t := by
  obtain ⟨e,f⟩ := ext (Weight.actual k o W) (filtered_lie P _ _) T g a b ha hb t
  rw [hc] at e
  simp only [he,hc] at f
  exact ⟨zero_limit e (T.marked_zero _ _ _),sub_eq_zero.mp
    (zero_limit f (fun n => by rw [marked_zero,mixed_zero,add_zero]))⟩

#print axioms DR214
#print axioms zero_limit
#print axioms transport
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
