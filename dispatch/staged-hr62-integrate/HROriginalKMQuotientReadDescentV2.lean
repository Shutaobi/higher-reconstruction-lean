import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Faithful restriction detects the kernel of a proposed read:
a factorization through a surjective ring read on the restricted
piece then comes from a unique factorization on the original ring. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMQuotientReadDescent
universe u
variable {A B G D : Type u} [CommRing A] [CommRing B] [CommRing G] [CommRing D]
variable (π : A →+* B) (hπ : Function.Surjective π)
variable (r : A →+* G) (d : G →+* D) (hd : Function.Injective d) (s : B →+* D)
variable (hs : d.comp r = s.comp π)

include hd hs in
private theorem proposedRead_kills_kernel (x : A) (hx : x ∈ RingHom.ker π) : r x = 0 := by
  apply hd
  have h := DFunLike.congr_fun hs x
  change d (r x) = s (π x) at h
  rw [h, RingHom.mem_ker.mp hx, map_zero, map_zero]

def descendQuotientRead : B →+* G :=
  (Ideal.Quotient.lift (RingHom.ker π) r (proposedRead_kills_kernel π r d hd s hs)).comp
    (RingHom.quotientKerEquivOfSurjective hπ).symm.toRingHom

theorem descendQuotientRead_reads :
    (descendQuotientRead π hπ r d hd s hs).comp π = r := by
  apply RingHom.ext
  intro x
  let e : A ⧸ RingHom.ker π ≃+* B := RingHom.quotientKerEquivOfSurjective hπ
  have he : e.symm (π x) = Ideal.Quotient.mk (RingHom.ker π) x := by
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    exact (RingHom.quotientKerEquivOfSurjective_apply_mk hπ x).symm
  change Ideal.Quotient.lift (RingHom.ker π) r (proposedRead_kills_kernel π r d hd s hs) (e.symm (π x)) = r x
  rw [he, Ideal.Quotient.lift_mk]

#print axioms descendQuotientRead_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMQuotientReadDescent
