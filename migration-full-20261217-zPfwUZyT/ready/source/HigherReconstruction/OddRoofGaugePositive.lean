import HigherReconstruction.OddRoofGaugeTri
import HigherReconstruction.OddRoofNetwork

/-! The actual adjusted log lies in degree 0 of the positive normalized
odd DGLA. Its arity-one estimate uses triangularity, not just arity. -/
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
open HigherReconstruction.ContactFormal.BarLog
open Gauge
variable [CharZero k]

def order (x : E P) : ℕ := P.size x.1

theorem order_cap (x : E P) : order P x ≤ Fintype.card I :=
  Int.ofNat_le.mp (exterior_bound P x)

structure GaugeData (f : Arrays P) : Prop where
  graded : Graded (gr P) (gr P) f
  strict : Strict (P.u,0) (P.u,0) f
  tangent : ∀ x y, f [x] y - Finsupp.single x (1:k) y ≠ 0 → order P x < order P y

omit [CharZero k] in
theorem triangle (h : GaugeData P f) : Triangular (deviation f) (order P) := by
  apply taylor_triangular (order P) f (unary f)
  · exact fun x => (unary_single f x).symm
  · intro x y hxy
    rw [unary_single] at hxy
    exact h.tangent x y hxy

theorem nilpotence (h : GaugeData P f) : LocallyNilpotent (deviation f) :=
  triangular_locally_nilpotent (deviation f) (order P) (Fintype.card I) (order_cap P)
    (triangle P h)

def gaugeLog (f : Arrays P) (h : GaugeData P f) : Arrays P :=
  Characteristic.read (logarithm (deviation f) (nilpotence P h))

theorem log_pack (h : GaugeData P f) :
    pack (gr P) 0 (gaugeLog P f h) = logarithm (deviation f) (nilpotence P h) :=
  log_closed h.graded _

theorem log_member (h : GaugeData P f) : gaugeLog P f h ∈ oddC P 0 :=
  ⟨log_normal h.strict _,(log_form h.graded _).read_grade⟩

theorem log_positive (h : GaugeData P f) (large : 3*((Fintype.card I:ℤ)+1) < M) :
    gaugeLog P f h ∈ Pos P .odd M 0 := by
  refine (tail_iff P).mpr ⟨log_member P h,?_⟩
  intro w z hz
  change 1 ≤ weight P M true w z
  rw [weight,change_of_grade P (mode:=true) (log_member P h).2 hz]
  match w with
  | [] =>
    rw [gaugeLog,log_nil] at hz
    simp at hz
  | [x] =>
    have t := log_unary (triangle P h) (nilpotence P h) x z hz
    simp only [order] at t
    simp only [List.length_cons,List.length_nil,Nat.cast_succ,Nat.cast_zero,
      changeExt,degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,exterior]
    ring_nf
    omega
  | x::y::w =>
    have g := (exterior_interval P (x::y::w) z).1
    have hp : 0 < (M-2*(Fintype.card I:ℤ)-1)*(((x::y::w).length:ℤ)-1) :=
      mul_pos (by omega) (by simp)
    have hl : 0 ≤ (Fintype.card I:ℤ)*(((x::y::w).length:ℤ)-2) :=
      mul_nonneg (Nat.cast_nonneg _) (by simp;omega)
    linarith [show 2 ≤ ((x::y::w).length:ℤ) by simp;omega]

#print axioms triangle
#print axioms nilpotence
#print axioms log_pack
#print axioms log_member
#print axioms log_positive
end Prism
end Taylor
end HigherReconstruction.OddRoof
