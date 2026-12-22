import HigherReconstruction.GZBasis

/-! A supplied weakly continuous path chart has a genuinely continuous
inverse: each original predual test is a finite combination of the very
path tests. This does not assert that the VdB model has such a chart. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Chart
open HigherReconstruction.PCTensor
open scoped Classical
universe u
variable {k V Y : Type u} [Field k] [AddCommGroup V] [Module k V]
variable (L : Chart k V Y)

theorem values_symm_finite_read (v : V) :
    ∃ s : Finset Y, ∀ x y : Y → k, (∀ p ∈ s, x p = y p) →
      (L.values.symm x) v = (L.values.symm y) v := by
  classical
  have hv : v ∈ Submodule.span k (Set.range L.test) := L.spanning Submodule.mem_top
  refine Submodule.span_induction
    (p := fun z _ => ∃ s : Finset Y, ∀ x y : Y → k,
      (∀ j ∈ s, x j = y j) → (L.values.symm x) z = (L.values.symm y) z)
    ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j,rfl⟩
    refine ⟨{j}, fun x y h => ?_⟩
    simpa only [L.test_value, LinearEquiv.apply_symm_apply] using
      h j (Finset.mem_singleton_self j)
  · exact ⟨∅, fun _ _ _ => by simp only [map_zero]⟩
  · rintro z w _ _ ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s ∪ t, fun x y h => ?_⟩
    rw [map_add,map_add,hs x y (fun j hj => h j (Finset.mem_union_left _ hj)),
      ht x y (fun j hj => h j (Finset.mem_union_right _ hj))]
  · rintro a z _ ⟨s,hs⟩
    refine ⟨s, fun x y h => ?_⟩
    rw [map_smul,map_smul,hs x y h]

theorem values_symm_continuous_of_finite_reads :
    @Continuous (Y → k) (Dual k V)
      (pointTopology (fun x : Y → k => fun y : Y => x y))
      (weak k V) L.values.symm := by
  classical
  letI : TopologicalSpace (Y → k) := pointTopology (fun x : Y → k => fun y : Y => x y)
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := discreteTopology_bot _
  change @Continuous _ _ _
    (pointTopology (fun f : Dual k V => fun v : V => f v)) L.values.symm
  apply continuous_point
  intro v
  rw [continuous_def]
  intro U _
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨s,hs⟩ := L.values_symm_finite_read v
  let B (j : s) : Set (Y → k) := { y | y j.val = x j.val }
  have hB (j : s) : IsOpen (B j) :=
    (isOpen_discrete ({x j.val} : Set k)).preimage
      (point_continuous (fun z : Y → k => fun w : Y => z w) j.val)
  refine ⟨⋂ j, B j, ?_, isOpen_iInter_of_finite hB,
    Set.mem_iInter.mpr (fun _ => rfl)⟩
  intro y hy
  change (L.values.symm y) v ∈ U
  rw [hs y x (fun j hj => Set.mem_iInter.mp hy ⟨j,hj⟩)]
  exact hx

#print axioms values_symm_finite_read
#print axioms values_symm_continuous_of_finite_reads
end HigherReconstruction.PCDual.GZ.Chart
end
