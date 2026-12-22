import HigherReconstruction.GZRowFiniteSection
import Mathlib.Topology.Algebra.Ring.Basic

/-! Closed image and a strict continuous quotient for real coordinate products. -/
noncomputable section
namespace HigherReconstruction.PCDual.RowFinite
open Finsupp

variable {k I J : Type*} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]

omit [T2Space k] in
theorem pair_continuous (test : I →₀ k) : Continuous (fun x : I → k => pair x test) := by
  simp only [pair,lsum_apply,Finsupp.sum,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul]
  exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)

omit [T2Space k] in
theorem act_continuous (rows : J → (I →₀ k)) : Continuous (act rows) :=
  continuous_pi (fun j => pair_continuous (rows j))

theorem range_closed (rows : J → (I →₀ k)) : IsClosed (Set.range (act rows)) := by
  have e : Set.range (act rows) =
      ⋂ t : LinearMap.ker (transpose rows), { y | pair y t.1 = 0 } := by
    ext y
    rw [range_iff,Set.mem_iInter]
    constructor
    · exact fun h t => h _ t.2
    · exact fun h t ht => h ⟨t,ht⟩
  rw [e]
  exact isClosed_iInter (fun t => isClosed_eq (pair_continuous t.1) continuous_const)

omit [T2Space k] in
theorem range_section (rows : J → (I →₀ k)) :
    ∃ s : Set.range (act rows) → (I → k), Continuous s ∧
      ∀ y : Set.range (act rows), act rows (s y) = y.1 := by
  obtain ⟨cols,hcols⟩ := row_finite_section rows
  exact ⟨fun y => act cols y.1, (act_continuous cols).comp continuous_subtype_val,
    fun y => hcols y.1 y.2⟩

omit [T2Space k] in
theorem quotient_range (rows : J → (I →₀ k)) :
    Topology.IsQuotientMap (fun x : I → k => (⟨act rows x,⟨x,rfl⟩⟩ : Set.range (act rows))) := by
  obtain ⟨s,hs,hsinv⟩ := range_section rows
  let f : (I → k) → Set.range (act rows) := fun x => ⟨act rows x,⟨x,rfl⟩⟩
  have hcont : Continuous f := (act_continuous rows).subtype_mk _
  have hInv : Function.RightInverse s f := fun y => Subtype.ext (hsinv y)
  refine Topology.isQuotientMap_iff.mpr ⟨hInv.surjective,fun U => ⟨fun h => h.preimage hcont,?_⟩⟩
  intro h
  have H := h.preimage hs
  convert H using 1
  ext y
  change y ∈ U ↔ f (s y) ∈ U
  rw [hInv y]

#print axioms range_closed
#print axioms quotient_range
end HigherReconstruction.PCDual.RowFinite
