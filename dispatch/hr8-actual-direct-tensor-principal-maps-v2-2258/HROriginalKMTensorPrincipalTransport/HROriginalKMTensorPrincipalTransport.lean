import HROriginalKMTensorPrincipalDirectInverse

/-! Instantiate the direct proof with the canonical typed localizations.
It compares an existing chart and principal open with their actual
tensors, under arbitrary base change. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorPrincipalTransport

open HROriginalKMTensorUniversalTools HROriginalKMTensorPrincipalDirect
universe u
variable (R S E F : Type u) [CommRing R] [CommRing S] [CommRing E] [CommRing F]
variable [Algebra R S] [Algebra R E] [Algebra R F]
variable (d : E) (b : E →+* F) (hb : b.comp (algebraMap R E) = algebraMap R F)
variable (e : Localization.Away d ≃+* F)
variable (he : e.toRingHom.comp (algebraMap E (Localization.Away d)) = b)

def tensorInduced_map : S ⊗[R] E →+* S ⊗[R] F :=
  baseChangeRingMap (R := R) (S := S) b hb

private def concreteData :
    Data R S E F (Localization.Away d) (Localization.Away (tensorRightRing R S E d)) where
  d := d
  b := b
  bOver := hb
  origLoc := inferInstance
  newLoc := inferInstance
  e := e
  reads := he

def actualTensorPrincipalTransport :
    Localization.Away (tensorRightRing R S E d) ≃+* S ⊗[R] F :=
  (concreteData R S E F d b hb e he).actualTensorEquiv

theorem actualTensorPrincipalTransport_reads (z : S ⊗[R] E) :
    actualTensorPrincipalTransport R S E F d b hb e he
        (algebraMap (S ⊗[R] E) (Localization.Away (tensorRightRing R S E d)) z) =
      tensorInduced_map R S E F b hb z :=
  (concreteData R S E F d b hb e he).actualTensorEquiv_reads z

#print axioms actualTensorPrincipalTransport
#print axioms actualTensorPrincipalTransport_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorPrincipalTransport
