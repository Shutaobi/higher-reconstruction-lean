import HigherReconstruction.FVSeries

/-!
# Marked Karmazyn deletion to the actual D₅ completed moment algebra
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}


set_option synthInstance.maxHeartbeats 700000
set_option maxHeartbeats 1800000
variable [CharZero K] [Algebra (Cartan K) (Base K)]
    {U : Type u} [Ring U] [Algebra (Cartan K) U]

abbrev Specialized (K U : Type u) [Field K] [Ring U] [Algebra (Cartan K) U]
    [Algebra (Cartan K) (Base K)] := Base K ⊗[Cartan K] U

variable [Algebra (Surface c) (Specialized K U)]
    [Algebra K (GermTensor c (Specialized K U))]
    [IsScalarTower K (Local.BaseRing c) (GermTensor c (Specialized K U))]
    [Module.Finite (Local.BaseRing c) (GermTensor c (Specialized K U))]
    [Nontrivial (GermTensor c (Specialized K U))]
    {dx : Diagram (MvPolynomial.X : Weyl.Vec (Cartan K)) U}

theorem marked_series (marked : algebraMap (Cartan K) (Base K) = parameter c)
    (p : Presented dx) (action : DiskAction c (Specialized K U)) :
    ∃ Φ : GermTensor c (Specialized K U) ≃ₐ[K] Disk.Quot c,
      (∀ i, Φ ((1:Local.BaseRing c) ⊗ₜ[Surface c] ((1:Base K) ⊗ₜ[Cartan K] dx.E i)) =
        vtx (ideal K) (Weyl.diskArc c) i) ∧
      (∀ a, Φ ((1:Local.BaseRing c) ⊗ₜ[Surface c] ((1:Base K) ⊗ₜ[Cartan K] dx.X a)) =
        arr (ideal K) (Weyl.diskArc c) a) ∧
      Matched (ideal K) (Disk.Quot c) (maximal c) (GermTensor c (Specialized K U)) 13 Φ.toRingEquiv := by
  let q := disk_presented marked p
  obtain ⟨Φ,eq,cont⟩ := formal_series q action
  refine ⟨Φ,fun i => ?_,fun a => ?_,cont⟩
  · exact (eq _).trans (q.toSeries_e (ideal K) i)
  · exact (eq _).trans (q.toSeries_a (ideal K) a)

#print axioms marked_series
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

