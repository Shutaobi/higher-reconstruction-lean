import HigherReconstruction.FVOrdinary

/-!
# The geometric marks and the actual disk action on stable endomorphisms
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel



namespace GeometryMap

/-- The images of the five surviving summands and eight chosen arrows.
No presentation or generation property is assumed for these symbols. -/
structure Symbols (A : Type u) where
  vertex : V → A
  arrow : Edge → A

section
variable {R Γ E M : Type u} [CommRing R] [Ring Γ] [Ring E] [Algebra R Γ] [Algebra R E]
    [AddCommGroup M] [Module R M]
    {i : Γ →ₐ[R] E} (u : i.range →ₐ[R] Module.End R (R × M))

def image (x : Γ) : Stable R M :=
  Ideal.Quotient.mk (freeIdeal R M) (clip (u (i.rangeRestrict x)))

theorem image_scalar (r : R) : image u (algebraMap R Γ r) = algebraMap R (Stable R M) r := by
  rw [image,i.rangeRestrict.commutes,u.commutes]
  rfl

def marked (v : Option V → Γ) (w : Edge → Γ) : Symbols (Stable R M) :=
  ⟨fun j => image u (v (some j)),fun a => image u (w a)⟩
end

variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]

def scalarAt (c : K) (M : Type u) [AddCommGroup M] [Module (Local.BaseRing c) M]
    (a : Base K) : Stable (Local.BaseRing c) M :=
  algebraMap (Local.BaseRing c) (Stable (Local.BaseRing c) M)
    (Ideal.Quotient.mk (Local.equation c) (Section.axis a))

def Matches (s : Symbols (Stable (Local.BaseRing c) M))
    (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c) : Prop :=
  (∀ i, φ (s.vertex i) = Disk.vertex (Weyl.diskArc c) i) ∧
  (∀ a, φ (s.arrow a) = Disk.standard (Weyl.diskArc c) a) ∧
  ∀ r, φ (scalarAt c M r) = algebraMap (Base K) (Disk.Quot c) r

theorem central {B : Type u} [Ring B] [Algebra (Base K) B] [Algebra (Surface c) B]
    (h : DiskAction c B) (a : Base K) :
    algebraMap (Local.BaseRing c) (GermTensor c B)
      (Ideal.Quotient.mk (Local.equation c) (Section.axis a)) =
      (1:Local.BaseRing c) ⊗ₜ[Surface c] algebraMap (Base K) B a := by
  rw [←morphism_disk,←algebra_map,←h]
  let r : Surface c := Ideal.Quotient.mk (Affine.equation c) (MvPolynomial.C a)
  change algebraMap (Local.BaseRing c) _ (algebraMap (Surface c) _ r) =
    inc (Surface c) (Local.BaseRing c) B (algebraMap (Surface c) _ r)
  rw [AlgHom.commutes,IsScalarTower.algebraMap_apply (Surface c) (Local.BaseRing c)
    (Local.BaseRing c ⊗[Surface c] B)]

end GeometryMap
#print axioms GeometryMap.image_scalar
#print axioms GeometryMap.central
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

