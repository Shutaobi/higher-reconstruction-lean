import HigherReconstruction.OddRoofSeries
import HigherReconstruction.ContactBarExponential

/-! Pointwise evaluation without infinite rearrangements. Only the inner
sequence x must be locally finite. The left factors a need their partial
sums to stabilize individually on every vector; there is no joint bound. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Series
open Finset
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
set_option maxHeartbeats 800000

def Sums (a : ℕ → W) (x : W) :=
  ∃ N : ℕ, ∀ n ≥ N, ∑ i ∈ range n, a i = x

theorem determined {a : ℕ → W} {x y : W} (h : Sums a x) (g : Sums a y) : x = y := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  exact (hi _ (le_max_left i j)).symm.trans (hj _ (le_max_right i j))

theorem move (B : V →ₗ[k] W) {a : ℕ → V} {x : V} (h : Sums a x) :
    Sums (fun n => B (a n)) (B x) := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun n hn => by rw [← map_sum,hN _ hn]⟩

theorem triangle (F : ℕ → ℕ → W) (n : ℕ) :
    ∑ r ∈ range n, ∑ i ∈ range (r+1), F i (r-i) =
      ∑ i ∈ range n, ∑ j ∈ range (n-i), F i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i =>
      ∑ j ∈ range (n+1-i), F i j) n]
    rw [sum_range_succ (fun i => F i (n-i)) n]
    rw [← add_assoc,← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [show n+1-i=n-i+1 by have := mem_range.mp hi;omega,sum_range_succ]
    · simp

theorem evaluate (a : ℕ → V →ₗ[k] W) (x : ℕ → V) (A : V →ₗ[k] W) (v : V)
    (ha : ∀ y, Sums (fun i => a i y) (A y)) (hx : ∃ L, ∀ j ≥ L, x j = 0)
    (hv : Sums x v) :
    Sums (fun n => ∑ i ∈ range (n+1), a i (x (n-i))) (A v) := by
  choose N hN using fun j => ha (x j)
  obtain ⟨L,hL⟩ := hx
  obtain ⟨M,hM⟩ := hv
  refine ⟨M+L+(range L).sup N,fun n hn => ?_⟩
  rw [← hM n (by omega),map_sum]
  have rev (r : ℕ) :
      ∑ i ∈ range (r+1), a i (x (r-i)) =
        ∑ j ∈ range (r+1), a (r-j) (x j) := by
    symm
    rw [← Finset.sum_range_reflect (fun i => a i (x (r-i))) (r+1)]
    apply sum_congr rfl
    intro i hi
    have hh := mem_range.mp hi
    simp only [Nat.add_sub_cancel,show r-(r-i)=i by omega]
  simp only [rev]
  rw [triangle (fun j i => a i (x j)) n]
  apply sum_congr rfl
  intro i _
  by_cases e : i < L
  · have z : N i ≤ (range L).sup N := Finset.le_sup (f:=N) (mem_range.mpr e)
    exact hN i _ (by omega)
  · simp [hL i (by omega)]

open HigherReconstruction.ContactFormal.BarLog
variable [CharZero k]

omit [CharZero k] in
theorem exp_finite (N : Module.End k V) (nil : LocallyNilpotent N) (v : V) :
    ∃ L, ∀ j ≥ L, ex k N j v = 0 := by
  obtain ⟨q,hq⟩ := nil v
  exact ⟨q+1,fun j hj => by rw [ex,LinearMap.smul_apply,hq j (by omega),smul_zero]⟩

theorem expLog (N : Module.End k V) (nil : LocallyNilpotent N) (v : V) :
    Sums (fun n => ex k (logarithm N nil) n v) ((1+N) v) := by
  obtain ⟨q,hq⟩ := nil v
  refine ⟨q+1,fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    simp only [ex,LinearMap.smul_apply]
    exact exponentiate_logarithm N nil n v (fun i hi => hq i (by omega))

omit [CharZero k] in
theorem unipotent_surjective (N : Module.End k V) (nil : LocallyNilpotent N) :
    Function.Surjective (1+N : Module.End k V) := by
  intro v
  obtain ⟨q,hq⟩ := nil v
  let X := -N
  have e : 1+N = 1-X := by dsimp [X]; abel
  refine ⟨(∑ i ∈ range (q+1), X^i) v,?_⟩
  rw [e,← Module.End.mul_apply,← neg_sub,neg_mul,mul_geom_sum,LinearMap.neg_apply,LinearMap.sub_apply,Module.End.one_apply]
  rw [show X^(q+1) = (-1:k)^(q+1) • N^(q+1) by
    rw [← smul_pow]; simp [X],LinearMap.smul_apply,hq _ (by omega),smul_zero,zero_sub,neg_neg]

#print axioms evaluate
#print axioms expLog
#print axioms unipotent_surjective
end HigherReconstruction.OddRoof.Taylor.Series
