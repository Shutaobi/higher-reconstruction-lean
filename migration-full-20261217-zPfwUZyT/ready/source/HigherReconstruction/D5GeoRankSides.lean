import HigherReconstruction.D5GeoLatticeSides
import HigherReconstruction.D5GeoCornerCenter

/-!
The actual O-direct summands eA and Ae are finite free when the two
special and generic dimensions agree. The first of these summands
also descends a scalar multiple of the idempotent.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace GenericRank
open ResidueDual ResidueDual.Series Odd
open scoped TensorProduct
universe u
variable {K F R : Type u} [Field K] [Field F] [Algebra (O K) F]
    [Ring R] [Algebra (O K) R]

open Moment.MOV
variable {S G : Type u} [Ring S] [Algebra K S] [Ring G] [Algebra F G] [Algebra (O K) G]
    [IsScalarTower (O K) F G] (e : R) (ι : R →ₐ[O K] G)

variable [Algebra K R] [IsScalarTower K (O K) R]
    (idem : e*e=e) (f : R →ₐ[K] S) (onto : Function.Surjective f)
    (ker : ∀ x, f x=0 ↔ ∃ y, (PowerSeries.X:O K) • y=x)
    (sep : Separated K R) (inj : Function.Injective (algebraMap (O K) F))
    (full : ⊤ ≤ Submodule.span F (Set.range ι))

include idem onto ker sep inj full
theorem out_all [Module.Finite K S] (ne : e ≠ 0)
    (dim : Module.finrank K (out K (f e))=Module.finrank F (out F (ι e))) :
    Module.Free (O K) (out (O K) e) ∧ Odd.Row K e ∧
    ∀ a, e*a=a → ∀ s : F, ι a=s • ι e → ∃ r : O K, a=r • e := by
  obtain ⟨q⟩ := out_fibre e idem f onto ker
  letI := Module.Finite.equiv q.symm
  have sp := out_span e ι idem full
  have count := q.finrank_eq.trans dim
  have se := Lattice.separated (out (O K) e) sep
  have row : Odd.Row K e := by
    refine ⟨idem,ne,fun a ha hz => ?_⟩
    exact congrArg Subtype.val (Lattice.regular _ se inj sp count ⟨a,ha⟩ (Subtype.ext hz))
  refine ⟨(Lattice.free_and_inj _ se inj sp count).1,row,?_⟩
  intro a ha s h
  have pr : ¬ ∃ z : out (O K) e, (⟨e,idem⟩:out (O K) e)=(PowerSeries.X:O K) • z := by
    rintro ⟨z,eq⟩
    exact row.primitive sep ⟨z.val,congrArg Subtype.val eq⟩
  obtain ⟨r,hr⟩ := Lattice.scalar _ se inj sp count ⟨a,ha⟩ _ pr s (Subtype.ext h)
  exact ⟨r,congrArg Subtype.val hr⟩

theorem into_free [Module.Finite K S]
    (dim : Module.finrank K (into K (f e))=Module.finrank F (into F (ι e))) :
    Module.Free (O K) (into (O K) e) := by
  obtain ⟨q⟩ := into_fibre e idem f onto ker
  letI := Module.Finite.equiv q.symm
  exact (Lattice.free_and_inj _ (Lattice.separated _ sep) inj (into_span e ι idem full)
    (q.finrank_eq.trans dim)).1

end GenericRank
end HigherReconstruction.D5Contact.Formal.Geometry
