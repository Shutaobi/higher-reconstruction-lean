import HROriginalKMSpecHomBySections

/-! A surjective ring map induces a genuine categorical monomorphism
of schemes. Test schemes are arbitrary, not assumed affine. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecSurjectionMono

open HROriginalKMSpecHomBySections
universe u

private theorem read_comp_spec {W : Scheme.{u}} {R S : CommRingCat.{u}} (f : R ⟶ S) (a : W ⟶ Spec S) :
    (Scheme.ΓSpecIso R).inv ≫ (a ≫ Spec.map f).appTop =
      f ≫ ((Scheme.ΓSpecIso S).inv ≫ a.appTop) := by
  rw [Scheme.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

theorem nativeSpec_surjection_mono {R S : CommRingCat.{u}} (f : R ⟶ S)
    (hf : Function.Surjective f.hom) : Mono (Spec.map f) := by
  constructor
  intro W a b h
  apply affineTarget_coordinate_ext
  have he : f ≫ ((Scheme.ΓSpecIso S).inv ≫ a.appTop) = f ≫ ((Scheme.ΓSpecIso S).inv ≫ b.appTop) :=
    (read_comp_spec f a).symm.trans ((congrArg (fun k : W ⟶ Spec R =>
      (Scheme.ΓSpecIso R).inv ≫ k.appTop) h).trans (read_comp_spec f b))
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  obtain ⟨r, hr⟩ := hf s
  have hs := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp he) r
  simpa only [CommRingCat.comp_apply, hr] using hs

#print axioms nativeSpec_surjection_mono
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMSpecSurjectionMono
