import HigherReconstruction.D5GeoGenericRank
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
Equality of fibre dimensions for a separated O-module implies
freeness, injection into its spanning generic realization, and
compatibility with coordinates after arbitrary extension of the
fraction field.  These facts will only be used on the two rows
selected by an idempotent, not on the full deformed algebra.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace GenericRank
open ResidueDual ResidueDual.Series Odd
open scoped TensorProduct
universe u
variable {K F R : Type u} [Field K] [Field F] [Algebra (O K) F]

namespace Lattice
variable {M Z ι : Type u} [AddCommGroup M] [Module K M] [Module (O K) M]
    [IsScalarTower K (O K) M] [AddCommGroup Z] [Module F Z] [Module (O K) Z]
    [IsScalarTower (O K) F Z] [Fintype ι]
    (f : M →ₗ[O K] Z) (d : Rec K M ι)

omit [IsScalarTower K (O K) M] in
theorem expand (g : ι → O K) :
    f (d.combine g) = ∑ i, algebraMap (O K) F (g i) • f (d.gen i) := by
  unfold Rec.combine
  simp only [LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,IsScalarTower.algebraMap_smul]

theorem independent (sep : Separated K M)
    (span : ⊤ ≤ Submodule.span F (Set.range f)) (card : Fintype.card ι = Module.finrank F Z) :
    LinearIndependent F (fun i => f (d.gen i)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank _ card
  apply span.trans
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨g,rfl⟩ := d.onto sep x
  rw [expand (F:=F)]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i,rfl⟩)

omit [IsScalarTower K (O K) M] in
theorem read (li : LinearIndependent F (fun i => f (d.gen i)))
    (g h : ι → O K) (c : F) (hc : f (d.combine g) = c • f (d.combine h)) (i : ι) :
    algebraMap (O K) F (g i) = c * algebraMap (O K) F (h i) := by
  rw [expand (F:=F),expand (F:=F),Finset.smul_sum] at hc
  have z := Fintype.linearIndependent_iff.mp li
    (fun j => algebraMap (O K) F (g j) - c * algebraMap (O K) F (h j)) (by
      simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,hc,sub_self]) i
  exact sub_eq_zero.mp z

omit [IsScalarTower K (O K) M] in
theorem unique (inj : Function.Injective (algebraMap (O K) F))
    (li : LinearIndependent F (fun i => f (d.gen i))) : Function.Injective (f.comp d.combine) := by
  intro g h e
  funext i
  apply inj
  simpa only [one_mul] using read f d li g h 1 (by rw [one_smul]; exact e) i

variable [Module.Finite K (M ⧸ atX K M)]
    (sep : Separated K M) (inj : Function.Injective (algebraMap (O K) F))
    (span : ⊤ ≤ Submodule.span F (Set.range f))
    (card : Module.finrank K (M ⧸ atX K M) = Module.finrank F Z)
include sep inj span card

theorem free_and_inj : Module.Free (O K) M ∧ Function.Injective f := by
  let b := Module.Free.chooseBasis K (M ⧸ atX K M)
  obtain ⟨p,_⟩ := exists_lift b
  have li := independent f p sep span ((Module.finrank_eq_card_basis b).symm.trans card)
  have pi := unique f p inj li
  have pu : Function.Bijective p.combine := ⟨Function.Injective.of_comp pi,p.onto sep⟩
  constructor
  · exact Module.Free.of_equiv (LinearEquiv.ofBijective p.combine pu)
  · intro x y e
    obtain ⟨g,rfl⟩ := pu.2 x
    obtain ⟨h,rfl⟩ := pu.2 y
    exact congrArg p.combine (pi e)

end Lattice

end GenericRank
end HigherReconstruction.D5Contact.Formal.Geometry
