import HigherReconstruction.OddRoofPolyBound
import HigherReconstruction.OddRoofPolyConv
/-! The time-one point of the actual coefficientwise MC interval is
MC. This does not assume the terminal curvature: it evaluates every
finite jet of the quadratic convolution before passing to the limit. -/
noncomputable section
namespace HigherReconstruction.OddRoof.DiscChart.Weight
open Finset MvPowerSeries
open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open HigherReconstruction.Moser.FormalFlow
open HigherReconstruction.Characteristic.K.HExt
variable {k I : Type*} [Field k]
set_option maxHeartbeats 800000

variable [DecidableEq I] [Fintype I] {z : Labels I} {W : ℕ}
  {G F : Poly k I} {p : ℕ → Poly k I}

theorem half_sum (z : Labels I) (n : ℕ) (p : ℕ → Poly k I) :
    half z (∑ i ∈ range n, p i) (∑ i ∈ range n, p i) =
      ∑ i ∈ range n, ∑ j ∈ range n, half z (p j) (p i) := by
  rw [← half_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,LinearMap.sum_apply]
  rfl

theorem master_at (h : Time W 1 p) (u : AtOne W p F)
    (curv : ∀ n s, ∑ x ∈ antidiagonal n, half z (p x.2) (p x.1) s = 0) :
    half z F F = 0 := by
  have hs := stream_iff.mpr h
  have hf := u.graded h
  apply ext
  intro j
  obtain ⟨n,hp,he⟩ := common_cut h u (wt W j)
  let S := ∑ i ∈ range n, p i
  have hS : S ∈ Pos k I W 1 := partial_mem hs n
  have hx := high_zero (half_respects z hf hS he he) (j:=j) (by omega)
  rw [map_sub,sub_eq_zero] at hx
  rw [hx,half_sum,map_zero,map_sum]
  simp only [map_sum]
  let v : ℕ × ℕ → k := fun x => entry j (half z (p x.2) (p x.1))
  have tail : ∀ t : ℕ × ℕ, n ≤ t.1 ∨ n ≤ t.2 → v t = 0 := by
    intro t ht
    rcases ht with hi|hi
    · exact high_zero (half_space z (hs.pos t.2) (hp t.1 hi)) (j:=j) (by omega)
    exact high_zero (half_space z (hp t.2 hi) (hs.pos t.1)) (j:=j) (by omega)
  rw [finite_square v n tail]
  apply Finset.sum_eq_zero
  intro d _
  have hc : (∑ x ∈ antidiagonal d, half z (p x.2) (p x.1)) = 0 := by
    funext s
    rw [Finset.sum_apply]
    exact curv d s
  have eq := congrArg (entry j) hc
  rw [map_sum,map_zero] at eq
  exact eq

theorem Step.finish (r : Step z W G F) : Point z W F := by
  obtain ⟨hg,ht⟩ := mem_space.mp (r.final.graded r.closed)
  exact ⟨hg,ht,congrFun (master_at r.closed r.final r.master)⟩

#print axioms half_sum
#print axioms master_at
#print axioms Step.finish
end HigherReconstruction.OddRoof.DiscChart.Weight
