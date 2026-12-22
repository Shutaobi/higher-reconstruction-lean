import HigherReconstruction.D5GeoCechMarkedSpecialize
import HigherReconstruction.D5GeoCechRingCut

/-! Compare distinct targets only through the exact common time kernel.
The comparison preserves both literal quotient maps and the central scalar. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time.MarkedSpecialization
universe u
variable {R S Γ A B : Type u} [CommRing R] [CommRing S]
  [Ring Γ] [Algebra R Γ] [Ring A] [Algebra S A] [Ring B] [Algebra S B]
  {f : FibreMap R S}
  (p : MarkedSpecialization (Γ := Γ) (Δ := A) f)
  (q : MarkedSpecialization (Γ := Γ) (Δ := B) f)

theorem ker_red_eq_of_sameTime : RingHom.ker p.red = RingHom.ker q.red := by
  ext x
  change (p.red x = 0 ↔ q.red x = 0)
  exact (p.kernel x).trans (q.kernel x).symm

def sameTimeTargetRingEquiv : A ≃+* B :=
  (((RingHom.quotientKerEquivOfSurjective (f := p.red) p.onto).symm).trans
    (Ideal.quotEquivOfEq (p.ker_red_eq_of_sameTime q))).trans
      (RingHom.quotientKerEquivOfSurjective (f := q.red) q.onto)

theorem sameTimeTargetRingEquiv_red (x : Γ) :
    p.sameTimeTargetRingEquiv q (p.red x) = q.red x := by
  let e := RingHom.quotientKerEquivOfSurjective (f := p.red) p.onto
  have h : p.red x = e (Ideal.Quotient.mk (RingHom.ker p.red) x) := rfl
  rw [h]
  change (RingHom.quotientKerEquivOfSurjective (f := q.red) q.onto)
    ((Ideal.quotEquivOfEq (p.ker_red_eq_of_sameTime q))
      (e.symm (e (Ideal.Quotient.mk (RingHom.ker p.red) x)))) = q.red x
  rw [e.symm_apply_apply]
  rfl

def sameTimeTargetAlgEquiv : A ≃ₐ[S] B where
  toRingEquiv := p.sameTimeTargetRingEquiv q
  commutes' s := by
    obtain ⟨r, rfl⟩ := f.onto s
    change p.sameTimeTargetRingEquiv q (algebraMap S A (f.q r)) =
      algebraMap S B (f.q r)
    rw [← p.scalars r, p.sameTimeTargetRingEquiv_red q, q.scalars r]

theorem sameTimeTargetAlgEquiv_red (x : Γ) :
    p.sameTimeTargetAlgEquiv q (p.red x) = q.red x :=
  p.sameTimeTargetRingEquiv_red q x

theorem sameTimeTargetAlgEquiv_symm_red (x : Γ) :
    (p.sameTimeTargetAlgEquiv q).symm (q.red x) = p.red x := by
  apply (p.sameTimeTargetAlgEquiv q).injective
  rw [AlgEquiv.apply_symm_apply, p.sameTimeTargetAlgEquiv_red q]

#print axioms ker_red_eq_of_sameTime
#print axioms sameTimeTargetAlgEquiv
#print axioms sameTimeTargetAlgEquiv_red
#print axioms sameTimeTargetAlgEquiv_symm_red
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time.MarkedSpecialization
end
