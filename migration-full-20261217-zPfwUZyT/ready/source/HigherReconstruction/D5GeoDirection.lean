import HigherReconstruction.D5GeoCocentre

/-!
# The vector q(x)/t and its class before changing the central parameter

All divisions by t or α are represented by integral elements with
their defining multiplication equations. No cancellation of t in
the moment quotient or its cocentre occurs.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R : Type*} [CommRing R]

theorem diag_scale (I : Ideal R) (b : Weyl.Vec R) (s : R) (a : Weyl.Vec R) :
    diagA I b (s • a) = s • diagA I b a := by
  rw [diagA,diagA,← map_smul]
  congr 1
  simp [diag,Weyl.momentE]
  module

theorem diag_sum (I : Ideal R) (b : Weyl.Vec R) (a a' : Weyl.Vec R) :
    diagA I b (a+a') = diagA I b a + diagA I b a' := by
  rw [diagA,diagA,diagA,← map_add]
  congr 1
  simp [diag,Weyl.momentE]
  module

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

abbrev x (K : Type*) [Field K] := Weyl.diskArc (0:K)
abbrev α₀ := x K 0
def ρ : Base K := t * arcCore PowerSeries.C t 1

def direction : Weyl.Vec (Base K) :=
  fun i => ρ * Diagram.qDiv (x K) i

theorem rho_mul : (t : Base K) * ρ = α₀ := by
  change t * ρ = b1 PowerSeries.C PowerSeries.X (0:K)
  simp [ρ,b1,rootCore,t,_root_.sq,mul_assoc]

variable [CharZero K]

theorem t_direction (i : V) :
    (t : Base K) * direction i = Diagram.qvec (x K) i := by
  rw [direction,← mul_assoc,rho_mul]
  exact Diagram.integral_q (sign (0:K)) i

set_option maxHeartbeats 900000 in
theorem arc_change (c : K) (i : V) :
    Weyl.diskArc c i = x K i + PowerSeries.C c * direction i := by
  apply mul_left_cancel₀ (show (t : Base K) ≠ 0 from PowerSeries.X_ne_zero)
  rw [mul_add,mul_left_comm _ (PowerSeries.C c),t_direction]
  fin_cases i <;> simp [x,t,Diagram.qvec,Weyl.diskArc,Weyl.cartanArc,
    b1,b2,b3,b4,b5,rootCore] <;> ring

omit [CharZero K] in
theorem rho_minus : (t : Base K)^2 ∣ ρ-t := by
  unfold ρ
  rw [arcCore]
  refine ⟨PowerSeries.C (8/(1:K)) - PowerSeries.C (36/(1:K)^3)*t +
    PowerSeries.C (1000/(3*(1:K)^5))*t^2,?_⟩
  simp only [Int.cast_one,map_one]; ring

theorem rho_cycle : (ρ : Base K) • cycle (0:K) = (t:Base K) • cycle (0:K) := by
  obtain ⟨s,hs⟩ := rho_minus (K:=K)
  rw [← sub_eq_zero,← sub_smul,hs,mul_comm,mul_smul,killed,smul_zero]

abbrev tr₀ (K : Type*) [Field K] := tr (ideal K) (x K)
abbrev diag₀ (K : Type*) [Field K] := diagA (ideal K) (x K)


theorem twice_cycle :
    (2:Base K) • tr₀ K (cycle (0:K)) = tr₀ K (diag₀ K (Diagram.qDiv (x K))) := by
  have h : tr₀ K (cycle (0:K)) = (half:Base K) • tr₀ K (diag₀ K (Diagram.qDiv (x K))) :=
    class_cycle (0:K)
  rw [h,smul_smul,two_mul,halves,one_smul]

theorem trace_direction :
    tr₀ K (diag₀ K direction) = ((2:Base K)*t) • tr₀ K (cycle (0:K)) := by
  have e : diag₀ K direction = (ρ : Base K) • diag₀ K (Diagram.qDiv (x K)) :=
    diag_scale _ _ _ _
  rw [e,map_smul,← twice_cycle,mul_smul,← map_smul _ (t:Base K),← rho_cycle,map_smul,
    smul_comm (2:Base K) (ρ:Base K)]

theorem trace_variation (c : K) :
    tr₀ K (diag₀ K (Weyl.diskArc c)) = (PowerSeries.C c * (2*t)) • tr₀ K (cycle (0:K)) := by
  have e : diag₀ K (Weyl.diskArc c) = diag₀ K (x K) + PowerSeries.C c • diag₀ K direction := by
    rw [show Weyl.diskArc c = x K + PowerSeries.C c • (direction : Weyl.Vec (Base K)) from
      funext (arc_change c),diag₀,diag_sum,diag_scale]
  rw [e,map_add,map_smul,show tr₀ K (diag₀ K (x K)) = 0 from diag_zero _ _ _ halves,
    zero_add,trace_direction,smul_smul]


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
