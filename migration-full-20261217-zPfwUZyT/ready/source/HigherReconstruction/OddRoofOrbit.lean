import HigherReconstruction.OddRoofGaugePositive
import HigherReconstruction.OddRoofCurve
import HigherReconstruction.OddRoofInterval

/-! The constant gauge dt coefficient and the evolving correction
are in the *completed* positive filtration. No infinite expression
is interpreted as a Laurent power series. -/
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
variable (P : Palette k I)

variable {mode : Bool} {p c i a s n u e : ℤ} {f t : Arrays P}
variable {M : ℤ} {j l : Side} {a₀ b₀ : ℕ → Arrays P}
open Gauge
open Finset
variable [CharZero k] {X U : Arrays P}

theorem alpha_first (hx : X ∈ Pos P .odd M 0) (hu : U-(d P).m ∈ Pos P .odd M 1) :
    Gauge.correction (d P) X U 1 ∈ Pos P .odd M 1 := by
  have h := Gauge.correction_motion (d P) X U 0
  simp only [Nat.cast_zero,zero_add,one_smul,Finset.sum_range_one,
    Gauge.dt] at h
  change Gauge.Y (gr P) X U 1 = δ (d P) 0 (-X) + bracket (gr P) 1 0 (U-(d P).m) (-X) at h
  change Gauge.Y (gr P) X U 1 ∈ Pos P .odd M 1
  rw [h]
  have neg := (Pos P .odd M 0).neg_mem hx
  have t := tail_bracket P hu neg
  exact Submodule.add_mem _ (tail_d P neg) (tail_mono P (by decide : (1:ℤ) ≤ 1+1) t)

theorem alpha_decay (hx : X ∈ Pos P .odd M 0) (hu : U-(d P).m ∈ Pos P .odd M 1) (n : ℕ) :
    Gauge.correction (d P) X U (n+1) ∈ tail P .odd M ((n:ℤ)+1) 1 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add]
    exact alpha_first P hx hu
  | succ n ih =>
    have e := tail_bracket P hx ih
    rw [show (1:ℤ)+((n:ℤ)+1) = ((n+1:ℕ):ℤ)+1 by omega,zero_add] at e
    rw [Gauge.correction,Gauge.Y]
    exact Submodule.smul_mem _ _ e

theorem alpha_adic (hx : X ∈ Pos P .odd M 0) (hu : U-(d P).m ∈ Pos P .odd M 1) :
    Adic P .odd M 1 (Gauge.correction (d P) X U) := by
  constructor
  · rintro (_|n)
    · exact hu
    exact tail_mono P (by omega : (1:ℤ) ≤ n+1) (alpha_decay P hx hu n)
  · intro m
    refine ⟨m+1,?_⟩
    rintro (_|n) hn
    · omega
    exact tail_mono P (by omega : (m:ℤ)+1 ≤ n+1) (alpha_decay P hx hu n)

omit [CharZero k] in
theorem beta_adic (hx : X ∈ Pos P .odd M 0) :
    Adic P .odd M 0 (Gauge.dt X) := by
  constructor
  · rintro (_|n)
    · exact (Pos P .odd M 0).neg_mem hx
    exact Submodule.zero_mem _
  · intro m
    refine ⟨1,?_⟩
    rintro (_|n) hn
    · omega
    exact Submodule.zero_mem _

theorem interval_of_value (hx : X ∈ Pos P .odd M 0) (hu : U-(d P).m ∈ Pos P .odd M 1)
    (gu : ArrayGraded (gr P) 1 U) (h : U [] = 0)
    (sq : (insertionBar (gr P) U).comp (insertionBar (gr P) U) = 0)
    (hv : Reaches P .odd M 1 (Gauge.correction (d P) X U) t) :
    MCInterval P .odd M (U-(d P).m) t (Gauge.correction (d P) X U) (Gauge.dt X) where
  alpha := alpha_adic P hx hu
  beta := beta_adic P hx
  start := rfl
  finish := hv
  curvature := Gauge.correction_curve (d P) (tail_grade P hx) gu h sq
  evolution := Gauge.correction_motion (d P) X U

#print axioms alpha_first
#print axioms alpha_decay
#print axioms alpha_adic
#print axioms beta_adic
#print axioms interval_of_value
end Prism
end Taylor
end HigherReconstruction.OddRoof
