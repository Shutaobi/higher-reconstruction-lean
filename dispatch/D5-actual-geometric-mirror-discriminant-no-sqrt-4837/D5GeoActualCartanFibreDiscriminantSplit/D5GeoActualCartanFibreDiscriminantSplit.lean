import D5GeoActualCartanFamilyZeroRootSplit
import D5GeoActualCartanFibreQuotientDiscriminant

/-! The split literal D5 fibre and its actual quotient discriminant
need no extra square-root assumption. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable {K : Type u} [Field K] [CharZero K]

theorem actualCartanFibreJacobian_exists_iff_mirror_split (b : Vec K) :
    (∃ x y z, ActualCartanFibreJacobianPoint b x y z) ↔ Mirror b :=
  (actualCartanFibreJacobian_exists_iff_critical b).trans
    (actualFamilyCriticalPoint_exists_iff_mirror_split b)

namespace QuotientMap
variable {B : Type v} (Q : QuotientMap K B)

theorem actualCartanFibreJacobianDiscriminant_iff_disc_split (p : B) :
    Q.actualCartanFibreJacobianDiscriminant p ↔ Q.disc p := by
  constructor
  · rintro ⟨b, e, h⟩
    exact ⟨b, e, (actualCartanFibreJacobian_exists_iff_mirror_split b).mp h⟩
  · rintro ⟨b, e, h⟩
    exact ⟨b, e, (actualCartanFibreJacobian_exists_iff_mirror_split b).mpr h⟩

variable [TopologicalSpace K]

theorem lifted_of_actualCartanFibreJacobianDiscriminant_split
    {hol : (B ≃ B) → Prop} (klm : Q.KLM hol) {ρ : B ≃ B}
    (hh : hol ρ) (h : ∀ p, Q.actualCartanFibreJacobianDiscriminant (ρ p) ↔
      Q.actualCartanFibreJacobianDiscriminant p) : Q.FirstOrderLift ρ := by
  apply Q.lifted klm hh
  intro p
  exact (Q.actualCartanFibreJacobianDiscriminant_iff_disc_split (ρ p)).symm.trans
    ((h p).trans (Q.actualCartanFibreJacobianDiscriminant_iff_disc_split p))

#print axioms actualCartanFibreJacobianDiscriminant_iff_disc_split
#print axioms lifted_of_actualCartanFibreJacobianDiscriminant_split
end QuotientMap
#print axioms actualCartanFibreJacobian_exists_iff_mirror_split
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
