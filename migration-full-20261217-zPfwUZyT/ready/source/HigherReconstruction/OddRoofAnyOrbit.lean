import HigherReconstruction.OddRoofSigned
/-! An intrinsic version of the orbit calculation, on any of the three
sides. This covers the direct even case without DR or adjoining a square
root of the period. Only the log witness must lie in the chosen side. -/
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

namespace AnyOrbit
open HigherReconstruction.ContactFormal.BarLog

theorem alpha_first (hx : X ∈ Pos P j M 0) (hu : U-(raw P j).m ∈ Pos P j M 1) :
    Gauge.correction (raw P j) X U 1 ∈ Pos P j M 1 := by
  have h := Gauge.correction_motion (raw P j) X U 0
  simp only [Nat.cast_zero,zero_add,one_smul,Finset.sum_range_one,
    Gauge.dt] at h
  change Gauge.Y (wt j.parity P.g) X U 1 = δ (raw P j) 0 (-X) + bracket (wt j.parity P.g) 1 0 (U-(raw P j).m) (-X) at h
  change Gauge.Y (wt j.parity P.g) X U 1 ∈ Pos P j M 1
  rw [h]
  have neg := (Pos P j M 0).neg_mem hx
  have t := tail_bracket P hu neg
  exact Submodule.add_mem _ (tail_d P neg) (tail_mono P (by decide : (1:ℤ) ≤ 1+1) t)

theorem alpha_decay (hx : X ∈ Pos P j M 0) (hu : U-(raw P j).m ∈ Pos P j M 1) (n : ℕ) :
    Gauge.correction (raw P j) X U (n+1) ∈ tail P j M ((n:ℤ)+1) 1 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add]
    exact alpha_first P hx hu
  | succ n ih =>
    have e := tail_bracket P hx ih
    rw [show (1:ℤ)+((n:ℤ)+1) = ((n+1:ℕ):ℤ)+1 by omega,zero_add] at e
    rw [Gauge.correction,Gauge.Y]
    exact Submodule.smul_mem _ _ e

theorem alpha_adic (hx : X ∈ Pos P j M 0) (hu : U-(raw P j).m ∈ Pos P j M 1) :
    Adic P j M 1 (Gauge.correction (raw P j) X U) := by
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
theorem beta_adic (hx : X ∈ Pos P j M 0) :
    Adic P j M 0 (Gauge.dt X) := by
  constructor
  · rintro (_|n)
    · exact (Pos P j M 0).neg_mem hx
    exact Submodule.zero_mem _
  · intro m
    refine ⟨1,?_⟩
    rintro (_|n) hn
    · omega
    exact Submodule.zero_mem _

theorem interval_of_value (hx : X ∈ Pos P j M 0) (hu : U-(raw P j).m ∈ Pos P j M 1)
    (gu : ArrayGraded (wt j.parity P.g) 1 U) (h : U [] = 0)
    (sq : (insertionBar (wt j.parity P.g) U).comp (insertionBar (wt j.parity P.g) U) = 0)
    (hv : Reaches P j M 1 (Gauge.correction (raw P j) X U) t) :
    MCInterval P j M (U-(raw P j).m) t (Gauge.correction (raw P j) X U) (Gauge.dt X) where
  alpha := alpha_adic P hx hu
  beta := beta_adic P hx
  start := rfl
  finish := hv
  curvature := Gauge.correction_curve (raw P j) (tail_grade P hx) gu h sq
  evolution := Gauge.correction_motion (raw P j) X U

theorem core_limit (h : Reaches P j M 1 (Gauge.correction (raw P j) X U) t) (v : W P) :
    Series.Sums (fun n => corestrict (Gauge.F (wt j.parity P.g) X U n v))
      (corestrict (pack (wt j.parity P.g) 1 ((raw P j).m+t) v)) := by
  let R (n : ℕ) := corestrict.comp (Gauge.F (wt j.parity P.g) X U n)
  let Z := corestrict.comp (pack (wt j.parity P.g) 1 ((raw P j).m+t))
  apply Gauge.extend_sums R Z _ v
  intro w
  obtain ⟨i,hi⟩ := h (cutoff I M 1 w.length)
  refine ⟨i+1,fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    have e := word_vanish P (hi (n+1) (by omega)) w le_rfl
    rw [Pi.sub_apply,sub_eq_zero] at e
    have z : Z (word w) = ((raw P j).m+t) w := congrFun (pack_read _ _ _) w
    rw [z,Pi.add_apply,e]
    simp only [R,LinearMap.comp_apply,Gauge.single_core]
    rw [← Finset.sum_apply,Gauge.sum_correction (raw P j),Pi.add_apply]


#print axioms alpha_adic
#print axioms beta_adic
#print axioms interval_of_value
#print axioms core_limit
end AnyOrbit
end Prism
end Taylor
end HigherReconstruction.OddRoof
