import HigherReconstruction.OddRoofVertexDivide
import HigherReconstruction.OddRoofFlowTriangle

/-! Finite resummation of the projected curvature equation at one cut.
Use 2m+2 instead of m: every pair of possibly nonzero terms appears in
the triangular sum, so no interchange of infinite sums or continuity of
the bracket needs to be assumed. -/
noncomputable section
namespace HigherReconstruction.HRForms.Resum
open OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow
open Finset
variable {k U V Z : Type} [Field k] [CharZero k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]
set_option maxHeartbeats 440000

def divided (k : Type) [Field k] [Module k V] (F : ℕ → V) (n : ℕ) :=
  (n.factorial:k)⁻¹ • F n

theorem shifted (k : Type) [Field k] [CharZero k] [Module k Z] (H : ℕ → Z) (d n : ℕ) :
    (∑ i ∈ range (n+d), (i.factorial:k)⁻¹ • (i.choose d:k) • H (i-d)) =
      (d.factorial:k)⁻¹ • ∑ j ∈ range n, divided k H j := by
  induction n with
  | zero =>
    rw [zero_add,range_zero,sum_empty,smul_zero]
    exact sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi),Nat.cast_zero,zero_smul,smul_zero]
  | succ n ih =>
    rw [show n.succ+d = n+d+1 by omega,sum_range_succ,ih,sum_range_succ,smul_add,
      smul_smul,Vertex.factorial k (by omega : d ≤ n+d),Nat.add_sub_cancel,
      divided,mul_smul]

def diag (B : V →ₗ[k] V →ₗ[k] Z) (F : ℕ → V) (n : ℕ) :=
  ∑ i ∈ range (n+1), B (F i) (F (n-i))

theorem binomial (B : V →ₗ[k] V →ₗ[k] Z) (F : ℕ → V) (n : ℕ) :
    (n.factorial:k)⁻¹ • (∑ s : Finset (Fin n), B (F s.card) (F (n-s.card))) =
      diag B (divided k F) n := by
  rw [Vertex.count n (fun i => B (F i) (F (n-i))),smul_sum,diag]
  apply sum_congr rfl
  intro i hi
  rw [← Nat.cast_smul_eq_nsmul k,smul_smul,Vertex.factorial k (Nat.le_of_lt_succ (mem_range.mp hi)),
    divided,divided,map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm]

omit [CharZero k] in
theorem full_triangle (B : V →ₗ[k] V →ₗ[k] Z) (F : ℕ → V) (m : ℕ)
    (hf : ∀ j, m<j → F j = 0) :
    ∑ n ∈ range (2*m+2), diag B F n =
      B (∑ i ∈ range (2*m+2), F i) (∑ j ∈ range (2*m+2), F j) := by
  simp only [diag,map_sum,LinearMap.sum_apply]
  rw [triangle (fun i j => B (F i) (F j)),sum_comm (s:=range (2*m+2)) (t:=range (2*m+2))]
  apply sum_congr rfl
  intro i _
  apply sum_subset (range_mono (Nat.sub_le _ _))
  intro j _ hj
  simp only [mem_range] at hj
  by_cases hi : m < i
  · rw [hf i hi,map_zero,LinearMap.zero_apply]
  · rw [hf j (by omega),map_zero]

#print axioms shifted
#print axioms binomial
#print axioms full_triangle
end HigherReconstruction.HRForms.Resum
end
