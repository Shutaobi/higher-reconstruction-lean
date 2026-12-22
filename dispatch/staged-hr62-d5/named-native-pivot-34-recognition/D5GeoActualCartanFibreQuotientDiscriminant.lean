import D5GeoActualCartanFibreDiscriminant
import HigherReconstruction.D5GeoKLM

/-! The explicit Jacobian discriminant of the manuscript's fibre
passes to the same Weyl quotient as in the existing KLM interface. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.QuotientMap
universe u v
variable {K : Type u} [Field K] {B : Type v} (Q : QuotientMap K B)

def actualCartanFibreJacobianDiscriminant (p : B) : Prop :=
  ∃ b : Vec K, Q.proj b = p ∧ ∃ x y z, ActualCartanFibreJacobianPoint b x y z

variable [CharZero K]

theorem actualCartanFibreJacobianDiscriminant_iff_disc (p : B)
    (hsquare : ∀ b : Vec K, ∃ z : K, z^2 = -((familyG b).derivative.eval 0)) :
    Q.actualCartanFibreJacobianDiscriminant p ↔ Q.disc p := by
  constructor
  · rintro ⟨b, e, h⟩
    exact ⟨b, e, (actualCartanFibreJacobian_exists_iff_mirror b (hsquare b)).mp h⟩
  · rintro ⟨b, e, h⟩
    exact ⟨b, e, (actualCartanFibreJacobian_exists_iff_mirror b (hsquare b)).mpr h⟩

variable [TopologicalSpace K]

/-- This only applies the existing external KLM lifting theorem. The
automorphism is separately required to preserve the actual discriminant. -/
theorem lifted_of_actualCartanFibreJacobianDiscriminant
    (hsquare : ∀ b : Vec K, ∃ z : K, z^2 = -((familyG b).derivative.eval 0))
    {hol : (B ≃ B) → Prop} (klm : Q.KLM hol) {ρ : B ≃ B}
    (hh : hol ρ) (h : ∀ p, Q.actualCartanFibreJacobianDiscriminant (ρ p) ↔
      Q.actualCartanFibreJacobianDiscriminant p) : Q.FirstOrderLift ρ := by
  apply Q.lifted klm hh
  intro p
  exact (Q.actualCartanFibreJacobianDiscriminant_iff_disc (ρ p) hsquare).symm.trans
    ((h p).trans (Q.actualCartanFibreJacobianDiscriminant_iff_disc p hsquare))

#print axioms actualCartanFibreJacobianDiscriminant_iff_disc
#print axioms lifted_of_actualCartanFibreJacobianDiscriminant
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.QuotientMap
