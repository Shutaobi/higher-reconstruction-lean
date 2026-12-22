import HigherReconstruction.GZRowFiniteTopology

/-! Discrete ground field gives the coefficient product topology used for
completed path arrays. This is an exact specialization of the strict quotient. -/
noncomputable section
namespace HigherReconstruction.PCDual.RowFinite

variable {k I J : Type*} [Field k]

theorem discrete_closed (rows : J → (I →₀ k)) :
    letI : TopologicalSpace k := ⊥
    IsClosed (Set.range (act rows)) := by
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := ⟨rfl⟩
  exact range_closed rows

theorem discrete_quotient (rows : J → (I →₀ k)) :
    letI : TopologicalSpace k := ⊥
    Topology.IsQuotientMap
      (fun x : I → k => (⟨act rows x,⟨x,rfl⟩⟩ : Set.range (act rows))) := by
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := ⟨rfl⟩
  exact quotient_range rows

#print axioms discrete_closed
#print axioms discrete_quotient
end HigherReconstruction.PCDual.RowFinite
