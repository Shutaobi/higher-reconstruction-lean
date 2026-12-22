import D5ActualCentralCutRingPushout
import HigherReconstruction.HCScalars

/-! Replace the abstract R/(t) base of the same quotient square by
the supplied literal central fibre ring and its given map. The two
rings are compared through the exact principal kernel, not a chosen
abstract isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]

def actualCentralCutNamedQuotient (p : FibreMap R S) : ActualCentralCutRing p.t →+* S :=
  Ideal.Quotient.lift _ p.q (fun x hx => by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
    exact (p.ker x).mpr ⟨z, hz.symm⟩)

theorem actualCentralCutNamedQuotient_reads (p : FibreMap R S) (x : R) :
    actualCentralCutNamedQuotient p (actualCentralCutMap p.t x) = p.q x := rfl

def actualCentralCutNamedEquiv (p : FibreMap R S) : ActualCentralCutRing p.t ≃+* S :=
  RingEquiv.ofBijective (actualCentralCutNamedQuotient p) (by
    constructor
    · intro x y h
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change p.q a = p.q b at h
      apply Ideal.Quotient.eq.mpr
      apply Ideal.mem_span_singleton.mpr
      have hz : p.q (a - b) = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨z, e⟩ := (p.ker (a - b)).mp hz
      exact ⟨z, e.symm⟩
    · intro y
      obtain ⟨x, rfl⟩ := p.onto y
      exact ⟨actualCentralCutMap p.t x, actualCentralCutNamedQuotient_reads p x⟩)

theorem actualCentralCutNamedEquiv_reads (p : FibreMap R S) (x : R) :
    actualCentralCutNamedEquiv p (actualCentralCutMap p.t x) = p.q x :=
  actualCentralCutNamedQuotient_reads p x

def actualCentralCutNamedScalar (p : FibreMap R S) (f : R →+* A) :
    S →+* ActualCentralCutRing (f p.t) :=
  (actualCentralCutScalar f p.t).comp (actualCentralCutNamedEquiv p).symm.toRingHom

theorem actualCentralCutNamedScalar_reads (p : FibreMap R S) (f : R →+* A) (x : R) :
    actualCentralCutNamedScalar p f (p.q x) = actualCentralCutMap (f p.t) (f x) := by
  rw [← actualCentralCutNamedEquiv_reads p x]
  change actualCentralCutScalar f p.t
      ((actualCentralCutNamedEquiv p).symm (actualCentralCutNamedEquiv p (actualCentralCutMap p.t x))) = _
  simpa only [RingEquiv.symm_apply_apply] using actualCentralCutScalar_reads f p.t x

theorem actualCentralCutNamed_ring_pushout (p : FibreMap R S) (f : R →+* A) :
    IsPushout (CommRingCat.ofHom p.q) (CommRingCat.ofHom f)
      (CommRingCat.ofHom (actualCentralCutNamedScalar p f)) (CommRingCat.ofHom (actualCentralCutMap (f p.t))) := by
  let e := (actualCentralCutNamedEquiv p).toCommRingCatIso
  refine (actualCentralCut_ring_pushout f p.t).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp]
    apply CommRingCat.hom_ext
    exact RingHom.ext (actualCentralCutNamedEquiv_reads p)
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.comp_id]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change actualCentralCutScalar f p.t x = actualCentralCutScalar f p.t
      ((actualCentralCutNamedEquiv p).symm (actualCentralCutNamedEquiv p x))
    rw [RingEquiv.symm_apply_apply]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

#print axioms actualCentralCutNamedEquiv_reads
#print axioms actualCentralCutNamedScalar_reads
#print axioms actualCentralCutNamed_ring_pushout
end HigherReconstruction.D5ActualAffine
end
