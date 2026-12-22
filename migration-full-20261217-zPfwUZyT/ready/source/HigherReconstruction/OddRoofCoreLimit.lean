import HigherReconstruction.OddRoofFinalValue
import HigherReconstruction.OddRoofCurve
import HigherReconstruction.OddRoofEvaluate

/-! Projected summability of the conjugation orbit. This argument uses
a finite bound separately at each word and then finite linearity. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
variable {k A : Type*} [Field k] {g : A → ℤ} {p : ℤ}
set_option maxHeartbeats 900000

namespace Gauge
open Finset
variable {X U : Co k A}

variable {W : Type*} [AddCommGroup W] [Module k W]

theorem extend_sums (R : ℕ → Words k A →ₗ[k] W) (Z : Words k A →ₗ[k] W)
    (h : ∀ w, Series.Sums (fun n => R n (word w)) (Z (word w))) (x : Words k A) :
    Series.Sums (fun n => R n x) (Z x) := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0,fun n _ => by simp⟩
  | add x y hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    refine ⟨max i j,fun n hn => ?_⟩
    simp only [map_add,sum_add_distrib,hi n ((le_max_left _ _).trans hn),
      hj n ((le_max_right _ _).trans hn)]
  | single w c =>
    obtain ⟨i,hi⟩ := h (FreeMonoid.toList w)
    refine ⟨i,fun n hn => ?_⟩
    have e : Finsupp.single w c = c • word (k:=k) (FreeMonoid.toList w) := by
      change Finsupp.single w c = c • Finsupp.single w (1:k)
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    simp only [e,map_smul,← Finset.smul_sum,hi n hn]

theorem sum_correction (D : RawDG k g) (X U : Co k A) (n : ℕ) :
    ∑ i ∈ range (n+1), Y g X U i = D.m + ∑ i ∈ range (n+1), correction D X U i := by
  induction n with
  | zero => rw [sum_range_one,sum_range_one,Y,correction,add_sub_cancel]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i => correction D X U i) (n+1),add_assoc]
    rfl

theorem single_core (g : A → ℤ) (X U : Co k A) (n : ℕ) (w : List A) :
    corestrict (F g X U n (word w)) = Y g X U n w := congrFun (pack_read _ _ _) w

end Gauge
end HigherReconstruction.OddRoof.Taylor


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

theorem core_limit (h : Reaches P .odd M 1 (Gauge.correction (d P) X U) t) (v : W P) :
    Series.Sums (fun n => corestrict (Gauge.F (gr P) X U n v))
      (corestrict (pack (gr P) 1 ((d P).m+t) v)) := by
  let R (n : ℕ) := corestrict.comp (Gauge.F (gr P) X U n)
  let Z := corestrict.comp (pack (gr P) 1 ((d P).m+t))
  apply Gauge.extend_sums R Z _ v
  intro w
  obtain ⟨i,hi⟩ := h (cutoff I M 1 w.length)
  refine ⟨i+1,fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    have e := word_vanish P (hi (n+1) (by omega)) w le_rfl
    rw [Pi.sub_apply,sub_eq_zero] at e
    have z : Z (word w) = ((d P).m+t) w := congrFun (pack_read _ _ _) w
    rw [z,Pi.add_apply,e]
    simp only [R,LinearMap.comp_apply,Gauge.single_core]
    rw [← Finset.sum_apply,Gauge.sum_correction (d P),Pi.add_apply]

#print axioms Gauge.extend_sums
#print axioms Gauge.sum_correction
#print axioms core_limit
end Prism
end Taylor
end HigherReconstruction.OddRoof
