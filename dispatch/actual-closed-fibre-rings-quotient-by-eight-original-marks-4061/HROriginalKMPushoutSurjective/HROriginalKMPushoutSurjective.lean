import Mathlib.Algebra.Category.Ring.Constructions

/-! Concrete surjectivity, not categorical epimorphy, survives
a genuine commutative-ring pushout. Use its two actual read maps
and the installed tensor-product surjectivity theorem. -/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPushoutSurjective
universe u
variable {R A B Q : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing Q]
variable {f : R →+* A} {s : R →+* B} {a : A →+* Q} {b : B →+* Q}

theorem pushoutSurjectiveOld_surjective
    (H : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom s)
      (CommRingCat.ofHom a) (CommRingCat.ofHom b))
    (hf : Function.Surjective f) : Function.Surjective b := by
  letI : Algebra R A := f.toAlgebra
  letI : Algebra R B := s.toAlgebra
  let L : A →+* A ⊗[R] B := Algebra.TensorProduct.includeLeftRingHom
  let T : B →+* A ⊗[R] B := Algebra.TensorProduct.includeRight.toRingHom
  have H₀ : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom s)
      (CommRingCat.ofHom L) (CommRingCat.ofHom T) :=
    IsPushout.of_isColimit (CommRingCat.pushoutCoconeIsColimit R A B)
  let e := H₀.isoIsPushout _ _ H
  have he : (CommRingCat.ofHom T) ≫ e.hom = CommRingCat.ofHom b :=
    H₀.inr_isoIsPushout_hom _ _ H
  let E : A ⊗[R] B ≃+* Q := e.commRingCatIsoToRingEquiv
  have hT : Function.Surjective T := Algebra.TensorProduct.includeRight_surjective B hf
  intro x
  obtain ⟨y, hy⟩ := hT (E.symm x)
  refine ⟨y, ?_⟩
  have hy' : E (T y) = b y :=
    congrArg (fun (h : CommRingCat.of B ⟶ CommRingCat.of Q) => h.hom y) he
  exact hy'.symm.trans ((congrArg E hy).trans (E.apply_symm_apply x))

#print axioms pushoutSurjectiveOld_surjective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPushoutSurjective
