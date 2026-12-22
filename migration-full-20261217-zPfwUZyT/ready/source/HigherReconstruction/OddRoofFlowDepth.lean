import HigherReconstruction.OddRoofFlowRead
import HigherReconstruction.OddRoofPolyPure
/-! Cubic order gives the sharper individual Taylor row estimate:
weight at least (W-3) times the number of inputs, including Euler
variables in the ambient source. -/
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


variable {f : MvPowerSeries I k}

omit [CharZero k] in
theorem scalar_depth (hW : 3 < W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) :
    Weight.source f ∈ Weight.space k I W 1 ((W:ℤ)-3) := by
  apply Weight.mem_space.mpr
  refine ⟨Weight.pure_grade _,?_⟩
  intro s r e he
  have q : Weight.entry ⟨s,r,e⟩ (Weight.source f) ≠ 0 := he
  obtain ⟨hs,hr,hl,_⟩ := Weight.source_support hf q
  change s = ∅ at hs
  change r = 1 at hr
  change 3 ≤ e.degree at hl
  have h1 := mul_le_mul_of_nonneg_left (show (3 : ℤ) ≤ e.degree by omega)
    (show 0 ≤ (W : ℤ)-1 by omega)
  simp [hs,hr,Weight.weight,Weight.theta,Weight.eta]
  omega

omit [CharZero k] [Fintype I] in
theorem copies {x : LP k I} {p s : ℤ} (hx : x ∈ Weight.space k I W p s)
    (hs : 1 ≤ s) (n : ℕ) :
    Bound W (s*(n:ℤ)) (List.replicate n (p,x)) := by
  induction n with
  | zero => simpa using (Bound.empty (W:=W) (k:=k) (I:=I))
  | succ n ih =>
    rw [List.replicate_succ,Nat.cast_succ,mul_add,mul_one,add_comm]
    exact (Bound.one hx hs).concat ih

namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


omit [CharZero k] in
theorem point_depth (hW : 3 < W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3) (n : ℕ) :
    T.pointRow (Weight.source f) n ∈ tail P .even (W:ℤ) (((W:ℤ)-3)*((n:ℤ)+1)) 1 := by
  apply Submodule.smul_mem
  have q := T.estimate (copies (scalar_depth hW hf) (by omega) (n+1))
  have e := out_repeat (Weight.source f) (n+1) []
  rw [List.nil_append,out_nil] at e
  rwa [e,Nat.cast_succ] at q

omit [CharZero k] in
theorem point_estimate (hW : 3 < W)
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3)
    {w : List (E P)} {j : E P} {n : ℕ} (h : T.pointRow (Weight.source f) n w j ≠ 0) :
    ((W:ℤ)-3)*((n:ℤ)+1) ≤ weight P (W:ℤ) false w j :=
  le_of_not_gt (fun e => h (coefficient_zero (T.point_depth hW hf n) w j e))

#print axioms scalar_depth
#print axioms copies
#print axioms point_depth
#print axioms point_estimate
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
