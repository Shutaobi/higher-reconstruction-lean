import HigherReconstruction.DiagonalBRTVOrder
import Mathlib.Tactic.NoncommRing
noncomputable section
namespace HigherReconstruction.PointRecovery.Newton
universe u v w z
variable {A : Type u} [CommRing A] {J : Ideal A}
    {E : Type v} [AddCommGroup E] [Module A E]
    {N : Type w} [AddCommGroup N] [Module A N]
    {T : Type z} [AddCommGroup T] [Module A T]
    {i j : ℕ}
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 3500


variable {D : Type v} [Ring D] [Algebra A D]

def err {D : Type*} [Ring D] (x : D) := x*x - x

def sign {D : Type*} [Ring D] (x : D) := 1 - x - x

def cubic {D : Type*} [Ring D] (x : D) := x+x+x+x-1-1-1

omit [Algebra A D] in
theorem improve (x : D) :
    err (x + sign x * err x) = cubic (err x) * err x * err x := by
  unfold sign cubic err
  noncomm_ring

theorem product {x y : D} (h : x ∈ filtration J D i) (g : y ∈ filtration J D j) :
    x*y ∈ filtration J D (i+j) :=
  bilinear (LinearMap.mul A D) h g

theorem left {x : D} (h : x ∈ filtration J D i) (y : D) : y*x ∈ filtration J D i :=
  map (LinearMap.mul A D y) h

theorem right {x : D} (h : x ∈ filtration J D i) (y : D) : x*y ∈ filtration J D i :=
  map ((LinearMap.mul A D).flip y) h

theorem congruent {x y : D} (h : x-y ∈ filtration J D i) (g : err y ∈ filtration J D i) :
    err x ∈ filtration J D i := by
  have b := Submodule.sub_mem _ (Submodule.add_mem _ (right h x) (left h y)) h
  have eq : err x = (x-y)*x + y*(x-y) - (x-y) + err y := by
    unfold err
    noncomm_ring
  rw [eq]
  exact Submodule.add_mem _ b g

#print axioms improve
#print axioms congruent
end HigherReconstruction.PointRecovery.Newton
end
