import HigherReconstruction.PaperJoins.Sec081GenericSameSurjectivePresentationQuotientSupTransport
import HigherReconstruction.PaperJoins.Sec081ActualOppositeAxisIntersectionViaPolynomialPresentation

/-! A typed exact presentation data packet and its reduced
intersection-ring equivalence, with the original scalar read.
The generic constructor is deliberately independent of the
elaborated native tensor carrier. -/
noncomputable section
namespace HigherReconstruction.PresentationIntersection
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

structure ReducedNodePresentation81 (K : Type u) [Field K] (R : Type u) [CommRing R] where
  P : ClosedVPivotPoly K →+* R
  F : R →+* LineAffineRing K
  G : R →+* LineAffineRing K
  Ipoly : Ideal (ClosedVPivotPoly K)
  Jpoly : Ideal (ClosedVPivotPoly K)
  surj : Function.Surjective P
  hF : ∀ z : ClosedVPivotPoly K, F (P z) = 0 ↔ z ∈ Ipoly
  hG : ∀ z : ClosedVPivotPoly K, G (P z) = 0 ↔ z ∈ Jpoly
  polynomialNode : ∃ E : ClosedVPivotPoly K ⧸ (Ipoly ⊔ Jpoly) ≃+* K,
    ∀ k : K, E (Ideal.Quotient.mk _ (MvPolynomial.C k)) = k

variable {K R : Type u} [Field K] [CommRing R]

def ReducedNodePresentation81.reducedIntersection (D : ReducedNodePresentation81 K R) :
    { E : R ⧸ (RingHom.ker D.F ⊔ RingHom.ker D.G) ≃+* K //
      ∀ k : K, E (Ideal.Quotient.mk _ (D.P (MvPolynomial.C k))) = k } := by
  let I := RingHom.ker D.F
  let J := RingHom.ker D.G
  have hI : I.comap D.P = D.Ipoly := by
    ext z
    change D.F (D.P z) = 0 ↔ z ∈ D.Ipoly
    exact D.hF z
  have hJ : J.comap D.P = D.Jpoly := by
    ext z
    change D.G (D.P z) = 0 ↔ z ∈ D.Jpoly
    exact D.hG z
  have hh : I.comap D.P ⊔ J.comap D.P = D.Ipoly ⊔ D.Jpoly := by rw [hI,hJ]
  let H := quotient_sup_from_same_surjective_presentation81 D.P D.surj I J
  let q := Classical.choose H
  let p := Classical.choose D.polynomialNode
  let e := q.symm.trans ((Ideal.quotEquivOfEq hh).trans p)
  refine ⟨e,?_⟩
  intro k
  have hq := Classical.choose_spec H (MvPolynomial.C k)
  change q (Ideal.Quotient.mk _ (MvPolynomial.C k)) =
    Ideal.Quotient.mk _ (D.P (MvPolynomial.C k)) at hq
  change p ((Ideal.quotEquivOfEq hh)
    (q.symm (Ideal.Quotient.mk _ (D.P (MvPolynomial.C k))))) = k
  rw [← hq, RingEquiv.symm_apply_apply]
  change p (Ideal.Quotient.mk _ (MvPolynomial.C k)) = k
  exact Classical.choose_spec D.polynomialNode k

#print axioms ReducedNodePresentation81.reducedIntersection
end HigherReconstruction.PresentationIntersection
end
