import HigherReconstruction.OddRoofOrbit
import HigherReconstruction.OddRoofCoreLimit
import HigherReconstruction.OddRoofDescent

/-! The actual t=1 endpoint of the constant logarithmic gauge.
We use the local (word-dependent) exponential equality and the
intertwiner G b = b' G, without imposing a uniform bound on powers
or assuming the desired gauge equivalence. -/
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
open HigherReconstruction.ContactFormal.BarLog

abbrev Intertwines (f U V : Arrays P) :=
  (expand f).comp (insertionBar (gr P) U) = (insertionBar (gr P) V).comp (expand f)

variable {V : Arrays P}

theorem gauge_surj (hf : GaugeData P f) : Function.Surjective (expand f) := by
  have h : 1+deviation f = expand f := by unfold deviation;abel
  rw [← h]
  exact Series.unipotent_surjective _ (nilpotence P hf)

theorem target_square (hf : GaugeData P f) (h : Intertwines P f U V)
    (sq : (insertionBar (gr P) U).comp (insertionBar (gr P) U) = 0) :
    (insertionBar (gr P) V).comp (insertionBar (gr P) V) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := gauge_surj P hf x
  have e (z : W P) := LinearMap.congr_fun h z
  simp only [LinearMap.comp_apply] at e
  have s := LinearMap.congr_fun sq v
  rw [LinearMap.comp_apply,LinearMap.zero_apply] at s
  rw [LinearMap.comp_apply,← e,← e,s,map_zero,LinearMap.zero_apply]

theorem endpoint_value (hf : GaugeData P f) (gu : ArrayGraded (gr P) 1 U)
    (hu : U [] = 0) (hv : V [] = 0) (h : Intertwines P f U V)
    (ht : Reaches P .odd M 1 (Gauge.correction (d P) (gaugeLog P f hf) U) t) :
    t = V - (d P).m := by
  let X := gaugeLog P f hf
  let A := Gauge.F (gr P) X U
  let π : W P →ₗ[k] Letters k (E P) := corestrict
  let Z := π.comp (pack (gr P) 1 ((d P).m+t))
  have e : 1+deviation f = expand f := by unfold deviation;abel
  have E : (expand f).comp (A 0) = (insertionBar (gr P) V).comp (expand f) := by
    unfold A
    rw [Gauge.F_initial hu]
    exact h
  have step (n : ℕ) :
      Series.slope k A n =
        logarithm (deviation f) (nilpotence P hf) * A n -
          A n * logarithm (deviation f) (nilpotence P hf) := by
    rw [← log_pack]
    exact Gauge.F_step (log_member P hf).2 gu n
  have val : Z = π.comp (insertionBar (gr P) V) :=
    Series.final_value _ _ _ (nilpotence P hf) e A π Z step (core_limit P ht) E
  have j : (d P).m+t = V := by
    funext w
    rw [← pack_uncurved (gr P) hv] at val
    exact (congrFun (pack_read (gr P) 1 ((d P).m+t)) w).symm.trans
      ((LinearMap.congr_fun val (word w)).trans (congrFun (pack_read (gr P) 1 V) w))
  rw [← j,add_sub_cancel_left]

theorem gauge_interval (hf : GaugeData P f) (large : 3*((Fintype.card I:ℤ)+1) < M)
    (pos : U-(d P).m ∈ Pos P .odd M 1) (gu : ArrayGraded (gr P) 1 U)
    (hu : U [] = 0) (hv : V [] = 0) (h : Intertwines P f U V)
    (sq : (insertionBar (gr P) U).comp (insertionBar (gr P) U) = 0) :
    MCInterval P .odd M (U-(d P).m) (V-(d P).m)
      (Gauge.correction (d P) (gaugeLog P f hf) U) (Gauge.dt (gaugeLog P f hf)) := by
  have hx := log_positive P hf large
  obtain ⟨t,_,ht⟩ := reaches_exists P (alpha_adic P hx pos)
  rw [← endpoint_value P hf gu hu hv h ht]
  exact interval_of_value P hx pos gu hu sq ht

#print axioms gauge_surj
#print axioms target_square
#print axioms endpoint_value
#print axioms gauge_interval
end Prism
end Taylor
end HigherReconstruction.OddRoof
