
import HigherReconstruction.GZSandwichRows
import HigherReconstruction.GZRowFiniteTopology
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open Filter Topology
open scoped Classical
universe u
variable {k S T I J L : Type u} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]

def finiteCut (x : S → k) (a : Finset S) : S →₀ k :=
  Finsupp.onFinset a (fun s => if s ∈ a then x s else 0) (by
    intro i h
    by_contra hi
    exact h (if_neg hi))

omit [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] in
theorem finiteCut_agrees (x : S → k) (a : Finset S) (i : S) (h : i ∈ a) :
    finiteCut x a i = x i := if_pos h

omit [IsTopologicalRing k] [T2Space k] in
theorem finiteCoeffs_dense : DenseRange (fun x : S →₀ k => (x : S → k)) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi,Filter.mem_pi'] at hU
  obtain ⟨a,t,ht,sub⟩ := hU
  refine ⟨finiteCut x a, sub ?_, ⟨finiteCut x a,rfl⟩⟩
  intro i hi
  change i ∈ a at hi
  rw [finiteCut_agrees x a i hi]
  exact mem_of_mem_nhds (ht i)

theorem row_image_closure (r : T → (S →₀ k)) :
    closure (Set.range (fun f : S →₀ k => RowFinite.act r f)) = Set.range (RowFinite.act r) := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ ⟨f,h⟩ => ⟨f,h⟩) (RowFinite.range_closed r)
  · rintro _ ⟨x,rfl⟩
    have hx := (finiteCoeffs_dense (S:=S) (k:=k)) x
    have he : RowFinite.act r '' Set.range (fun f : S →₀ k => (f : S → k)) =
      Set.range (fun f : S →₀ k => RowFinite.act r f) := by
      ext y; constructor
      · rintro ⟨_,⟨f,rfl⟩,rfl⟩; exact ⟨f,rfl⟩
      · rintro ⟨f,rfl⟩; exact ⟨f,⟨f,rfl⟩,rfl⟩
    have hs : Set.range (fun f : S →₀ k => (f : S → k)) ⊆
        RowFinite.act r ⁻¹' closure (Set.range (fun f : S →₀ k => RowFinite.act r f)) := by
      rintro _ ⟨f,rfl⟩
      exact subset_closure ⟨f,rfl⟩
    exact closure_minimal hs (isClosed_closure.preimage (RowFinite.act_continuous r)) hx

omit [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] in
theorem act_finite_sum (r : T → (S →₀ k)) (f : S →₀ k) (t : T) :
    RowFinite.act r f t = ∑ s ∈ f.support, f s * r t s := by
  classical
  unfold RowFinite.act RowFinite.pair
  rw [Finsupp.lsum_apply,Finsupp.sum]
  simp only [LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul]
  let U := (r t).support ∩ f.support
  have hl : ∑ s ∈ U, f s * r t s = ∑ s ∈ (r t).support, f s * r t s := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hn
    have hz : f i = 0 := Finsupp.notMem_support_iff.mp (fun h => hn (Finset.mem_inter.mpr ⟨hi,h⟩))
    rw [hz,zero_mul]
  have hr : ∑ s ∈ U, f s * r t s = ∑ s ∈ f.support, f s * r t s := by
    apply Finset.sum_subset Finset.inter_subset_right
    intro i hi hn
    have hz : r t i = 0 := Finsupp.notMem_support_iff.mp (fun h => hn (Finset.mem_inter.mpr ⟨h,hi⟩))
    rw [hz,mul_zero]
  exact hl.symm.trans hr

#print axioms row_image_closure
#print axioms act_finite_sum
end HigherReconstruction.PCDual.GZ.Literal

