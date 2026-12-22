import D5GeoKMOriginalRawRingPushoutWitness
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Extension of an ideal along a ring map gives the quotient pushout.
The stipulated quotient map is the one whose composite on the old
polynomial ambient is the actual new quotient composite. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalMappedIdealPushout
open HROriginalRawRingPushout
universe u
variable {P Q T : Type u} [CommRing P] [CommRing Q] [CommRing T]

private def mappedIdealQuotientLift (f : P →+* Q) (I : Ideal P) (J : Ideal Q)
    (hJ : I.map f = J) (a : P ⧸ I →+* T) (b : Q →+* T)
    (h : a.comp (Ideal.Quotient.mk I) = b.comp f) : Q ⧸ J →+* T := by
  refine Ideal.Quotient.lift J b ?_
  have hker : I.map f ≤ RingHom.ker b := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change f x ∈ RingHom.ker b
    apply RingHom.mem_ker.mpr
    have hx' : a (Ideal.Quotient.mk I x) = b (f x) := DFunLike.congr_fun h x
    rw [← hx', Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  intro x hx
  rw [← hJ] at hx
  exact RingHom.mem_ker.mp (hker hx)

theorem originalMappedIdealQuotient_isPushout (f : P →+* Q) (I : Ideal P) (J : Ideal Q)
    (g : P ⧸ I →+* Q ⧸ J) (hJ : I.map f = J)
    (hg : g.comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk J).comp f) :
    IsPushout (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom g) (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
  apply OriginalRawPushoutWitness.isPushout
  refine {
    square := hg
    desc := fun U _ a b h => mappedIdealQuotientLift (T := U) f I J hJ a b h
    desc_left := ?_
    desc_right := ?_
    desc_unique := ?_
  }
  · intro U _ a b h
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    have hx : g (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (f x) := DFunLike.congr_fun hg x
    change mappedIdealQuotientLift f I J hJ a b h (g (Ideal.Quotient.mk I x)) =
      a (Ideal.Quotient.mk I x)
    rw [hx]
    exact (DFunLike.congr_fun h x).symm
  · intro U _ a b h
    apply RingHom.ext
    intro x
    rfl
  · intro U _ a b h k _ hb
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro x
    exact DFunLike.congr_fun hb x

#print axioms originalMappedIdealQuotient_isPushout
end HigherReconstruction.D5Contact.HROriginalMappedIdealPushout
