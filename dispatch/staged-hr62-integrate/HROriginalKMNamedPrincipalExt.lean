import Mathlib.RingTheory.Localization.Away.Basic

/-! A specified presentation of a principal open detects maps out of
the actual localized chart by their original chart reads. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNamedPrincipalExt

universe u
variable {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]
variable (d : R) (e : Localization.Away d ≃+* S) (p : R →+* S)
variable (he : e.toRingHom.comp (algebraMap R (Localization.Away d)) = p)
variable (f g : S →+* U) (h : f.comp p = g.comp p)

include he h in
theorem namedPrincipal_hom_ext : f = g := by
  have hh : f.comp e.toRingHom = g.comp e.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    rw [RingHom.comp_assoc, RingHom.comp_assoc, he]
    exact h
  apply RingHom.ext
  intro x
  obtain ⟨y, hy⟩ := e.surjective x
  rw [← hy]
  exact DFunLike.congr_fun hh y

#print axioms namedPrincipal_hom_ext

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNamedPrincipalExt
