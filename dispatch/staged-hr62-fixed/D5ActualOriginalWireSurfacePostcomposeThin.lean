import HROriginalKMWireBase

/-! Generic original Wire quotient postcomposition, to keep the
two concrete old affine endpoints out of quotient elaboration. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
universe u v w
variable (K : Type u) [Field K]

theorem actualWireReadSurface_comp_of_eq {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    (f : FirstUProduct K →+* A) (g : A →+* B) (q : FirstUProduct K →+* B)
    (hf : f (firstUProdF K) = 0) (hq : q (firstUProdF K) = 0)
    (h : q = g.comp f) :
    readSurface K q hq = g.comp (readSurface K f hf) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro z
  change q (rawInAmbient K z) = g (f (rawInAmbient K z))
  exact DFunLike.congr_fun h (rawInAmbient K z)

#print axioms actualWireReadSurface_comp_of_eq
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalWireBase
end
