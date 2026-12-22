import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ContinuousOn

/-!
# Gluing the actual local orbit equalities in §7.2

The orbit relation is that of the given group action, not an abstract
“equivalent at both endpoints” predicate. A locally constant orbit class
on an open preconnected parameter set is globally constant, and gives
an actual acting group element. Local flow existence and connectedness
of the particular parameter set are separate inputs here.
-/

namespace HigherReconstruction.Moser.Pencil

open Set

variable {A G Z : Type*} [TopologicalSpace A] [Group G] [MulAction G Z]

theorem glueLocalOrbit (p : A → Z) (U : Set A) (hOpen : IsOpen U)
    (conn : IsPreconnected U)
    (localOrbit : ∀ t ∈ U, ∃ V : Set A, IsOpen V ∧ t ∈ V ∧
      ∀ t' ∈ U ∩ V, ∃ g : G, g • p t = p t')
    {x y : A} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ g : G, g • p x = p y := by
  let Q := Quotient (MulAction.orbitRel G Z)
  letI : TopologicalSpace Q := ⊥
  letI : DiscreteTopology Q := ⟨rfl⟩
  let q : A → Q := fun t => Quotient.mk (MulAction.orbitRel G Z) (p t)
  have near (t : A) (ht : t ∈ U) : ∃ V : Set A, IsOpen V ∧ t ∈ V ∧
      ∀ t' ∈ U ∩ V, q t' = q t := by
    obtain ⟨V,hV,htV,h⟩ := localOrbit t ht
    refine ⟨V,hV,htV,?_⟩
    intro t' ht'
    apply Quotient.sound
    exact MulAction.mem_orbit_iff.mpr (h t' ht')
  have hcont : ContinuousOn q U := (continuousOn_open_iff hOpen).mpr (by
    intro T _
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨V,hV,htV,h⟩ := near t ht.1
    refine Filter.mem_of_superset ((hOpen.inter hV).mem_nhds ⟨ht.1,htV⟩) ?_
    intro t' ht'
    refine ⟨ht'.1,?_⟩
    change q t' ∈ T
    exact (h t' ht').symm ▸ ht.2)
  exact MulAction.mem_orbit_iff.mp (Quotient.exact (conn.constant hcont hy hx))

#print axioms glueLocalOrbit

end HigherReconstruction.Moser.Pencil
