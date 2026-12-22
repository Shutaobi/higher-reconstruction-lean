import D5GeoKMOriginalRawRingPushoutWitness

/-! A specified commutative ring pushout over a quotient is also the
specified pushout over the original ring when both incoming legs are
the same composites. A cocone compatible over the source is compatible
over the quotient by surjectivity of that very quotient. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPushoutPrecomposeQuotient
open HigherReconstruction.D5Contact.HROriginalRawRingPushout
universe u
variable {R₀ R A B Q : Type u} [CommRing R₀] [CommRing R] [CommRing A] [CommRing B] [CommRing Q]
variable {f : R →+* A} {g : R →+* B} {a : A →+* Q} {b : B →+* Q}
variable (e : R₀ →+* R) (he : Function.Surjective e)

include he in
private theorem compatible_descends {T : Type u} [CommRing T] {α : A →+* T} {β : B →+* T}
    (h : α.comp (f.comp e) = β.comp (g.comp e)) : α.comp f = β.comp g := by
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := he x
  exact DFunLike.congr_fun h y

variable (P : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g)
    (CommRingCat.ofHom a) (CommRingCat.ofHom b))

include P he in
theorem pushout_precompose_surj :
    IsPushout (CommRingCat.ofHom (f.comp e)) (CommRingCat.ofHom (g.comp e))
      (CommRingCat.ofHom a) (CommRingCat.ofHom b) := by
  let D : OriginalRawPushoutWitness (f.comp e) (g.comp e) a b :=
    { square := by
        have h : a.comp f = b.comp g :=
          congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of Q => k.hom) P.w
        exact congrArg (fun k : R →+* Q => k.comp e) h
      desc := fun T _ α β h => (P.desc (CommRingCat.ofHom α) (CommRingCat.ofHom β)
        (CommRingCat.hom_ext (compatible_descends e he h))).hom
      desc_left := by
        intro T _ α β h
        exact congrArg (fun k : CommRingCat.of A ⟶ CommRingCat.of T => k.hom)
          (P.inl_desc _ _ (CommRingCat.hom_ext (compatible_descends e he h)))
      desc_right := by
        intro T _ α β h
        exact congrArg (fun k : CommRingCat.of B ⟶ CommRingCat.of T => k.hom)
          (P.inr_desc _ _ (CommRingCat.hom_ext (compatible_descends e he h)))
      desc_unique := by
        intro T _ α β h k ha hb
        have H : CommRingCat.ofHom f ≫ CommRingCat.ofHom α = CommRingCat.ofHom g ≫ CommRingCat.ofHom β := by
          apply CommRingCat.hom_ext
          exact compatible_descends e he h
        have hL := P.inl_desc (CommRingCat.ofHom α) (CommRingCat.ofHom β) H
        have hR := P.inr_desc (CommRingCat.ofHom α) (CommRingCat.ofHom β) H
        have hA : CommRingCat.ofHom a ≫ CommRingCat.ofHom k = CommRingCat.ofHom α :=
          CommRingCat.hom_ext ha
        have hB : CommRingCat.ofHom b ≫ CommRingCat.ofHom k = CommRingCat.ofHom β :=
          CommRingCat.hom_ext hb
        have hh : CommRingCat.ofHom k = P.desc (CommRingCat.ofHom α) (CommRingCat.ofHom β) H :=
          P.hom_ext (hA.trans hL.symm) (hB.trans hR.symm)
        exact congrArg (fun k : CommRingCat.of Q ⟶ CommRingCat.of T => k.hom) hh }
  exact D.isPushout

#print axioms pushout_precompose_surj
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPushoutPrecomposeQuotient
