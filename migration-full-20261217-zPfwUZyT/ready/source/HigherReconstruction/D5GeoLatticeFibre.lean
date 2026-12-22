import HigherReconstruction.D5GeoLatticeScalar

/-!
Restriction of a reduction map to a direct summand: the kernel on
the summand is still t times the summand, not just the intersection
with t times the ambient module. Also extend the spanning statement
in the generic fibre through a compatible projection.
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

variable {N : Type u} [AddCommGroup N] [Module K N]

omit [Module K M] [IsScalarTower K (O K) M] in
theorem separated (U : Submodule (O K) M) (s : Separated K M) : Separated K U := by
  intro x h
  apply Subtype.ext
  apply s
  intro n
  obtain ⟨y,hy⟩ := h n
  exact ⟨y.val,congrArg Subtype.val hy⟩

theorem fibre (U : Submodule (O K) M) (V : Submodule K N)
    (p : M →ₗ[O K] M) (q : N →ₗ[K] N)
    (pu : ∀ x, p x ∈ U) (fix : ∀ x ∈ U, p x=x) (qv : ∀ x, q x ∈ V)
    (fix' : ∀ x ∈ V, q x=x)
    (r : M →ₗ[K] N) (onto : Function.Surjective r)
    (ker : ∀ x, r x=0 ↔ ∃ y, (PowerSeries.X:O K) • y=x)
    (sq : ∀ x, r (p x) = q (r x)) : Nonempty ((U ⧸ atX K U) ≃ₗ[K] V) := by
  let l : U →ₗ[K] V := (r.comp (U.subtype.restrictScalars K)).codRestrict V (by
    intro x
    change r x.val ∈ V
    have h := sq x.val
    rw [fix _ x.property] at h
    rw [h]
    exact qv _)
  have ks : atX K U = LinearMap.ker l := by
    ext x
    rw [LinearMap.mem_ker,Subtype.ext_iff]
    change x ∈ atX K U ↔ r x.val=0
    rw [ker]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,rfl⟩
    · rintro ⟨y,hy⟩
      refine ⟨⟨p y,pu y⟩,Subtype.ext ?_⟩
      change (PowerSeries.X:O K) • p y=x.val
      rw [← map_smul,hy,fix _ x.property]
  have surj : Function.Surjective l := by
    intro z
    obtain ⟨x,hx⟩ := onto z.val
    exact ⟨⟨p x,pu x⟩,Subtype.ext (show r (p x)=z.val by rw [sq,hx,fix' _ z.property])⟩
  rw [ks]
  exact ⟨l.quotKerEquivOfSurjective surj⟩

omit [IsScalarTower K (O K) M] [Module K M] in
theorem span (U : Submodule (O K) M) (V : Submodule F Z)
    (p : M →ₗ[O K] M) (q : Z →ₗ[F] Z)
    (pu : ∀ x, p x ∈ U) (qv : ∀ x, q x ∈ V) (fix : ∀ x ∈ V, q x=x)
    (all : ⊤ ≤ Submodule.span F (Set.range f))
    (h : U →ₗ[O K] V) (sq : ∀ x, (h ⟨p x,pu x⟩).val = q (f x)) :
    ⊤ ≤ Submodule.span F (Set.range h) := by
  let l := q.codRestrict V qv
  have inc : Submodule.span F (Set.range f) ≤ (Submodule.span F (Set.range h)).comap l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span ⟨⟨p x,pu x⟩,Subtype.ext (sq x)⟩
  intro z _
  have hz : l z.val=z := Subtype.ext (fix _ z.property)
  rw [← hz]
  exact inc (all Submodule.mem_top)

end Lattice

end GenericRank
end HigherReconstruction.D5Contact.Formal.Geometry
