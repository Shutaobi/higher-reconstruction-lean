import HROriginalKMFiniteGeneratorsPushout
import D5GeoKMOriginalRawRingPushoutWitness

/-! The affine polynomial presentation after a specified ring base change
is an actual pushout square, not just a surjection or a re-computed
kernel. Each generator and the common base is read by the old arrow. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiniteGeneratorsPushout
open HigherReconstruction.D5Contact.HROriginalRawRingPushout
universe u
variable {R A B Q : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing Q]
variable {I : Type} (a : A →+* Q) (b : B →+* Q) (p : MvPolynomial I R →+* A)
variable {q : R →+* A} {s : R →+* B}
variable (P : IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom s)
    (CommRingCat.ofHom a) (CommRingCat.ofHom b))
variable (hp : p.comp MvPolynomial.C = q)

include hp in
private theorem pushedPolynomialCompatibility {T : Type u} [CommRing T]
    (α : A →+* T) (β : MvPolynomial I B →+* T)
    (h : α.comp p = β.comp (MvPolynomial.map s)) :
    α.comp q = (β.comp MvPolynomial.C).comp s := by
  apply RingHom.ext
  intro x
  have hz := DFunLike.congr_fun h (MvPolynomial.C x)
  change α (p (MvPolynomial.C x)) = β (MvPolynomial.map s (MvPolynomial.C x)) at hz
  rw [MvPolynomial.map_C] at hz
  exact (congrArg α (DFunLike.congr_fun hp x).symm).trans hz

private def pushedPolynomialLift {T : Type u} [CommRing T]
    (α : A →+* T) (β : MvPolynomial I B →+* T)
    (h : α.comp p = β.comp (MvPolynomial.map s)) : Q →+* T :=
  (P.desc (CommRingCat.ofHom α) (CommRingCat.ofHom (β.comp MvPolynomial.C))
    (CommRingCat.hom_ext (pushedPolynomialCompatibility p hp α β h))).hom

private theorem pushedPolynomialLift_left {T : Type u} [CommRing T]
    (α : A →+* T) (β : MvPolynomial I B →+* T)
    (h : α.comp p = β.comp (MvPolynomial.map s)) :
    (pushedPolynomialLift a b p P hp α β h).comp a = α :=
  congrArg (fun g : CommRingCat.of A ⟶ CommRingCat.of T => g.hom) (P.inl_desc _ _ (CommRingCat.hom_ext (pushedPolynomialCompatibility p hp α β h)))

private theorem pushedPolynomialLift_coeff {T : Type u} [CommRing T]
    (α : A →+* T) (β : MvPolynomial I B →+* T)
    (h : α.comp p = β.comp (MvPolynomial.map s)) :
    (pushedPolynomialLift a b p P hp α β h).comp b = β.comp MvPolynomial.C :=
  congrArg (fun g : CommRingCat.of B ⟶ CommRingCat.of T => g.hom) (P.inr_desc _ _ (CommRingCat.hom_ext (pushedPolynomialCompatibility p hp α β h)))

private theorem pushedPolynomialLift_right {T : Type u} [CommRing T]
    (α : A →+* T) (β : MvPolynomial I B →+* T)
    (h : α.comp p = β.comp (MvPolynomial.map s)) :
    (pushedPolynomialLift a b p P hp α β h).comp (pushedGeneratorRead a b p) = β := by
  apply MvPolynomial.ringHom_ext
  · intro x
    change pushedPolynomialLift a b p P hp α β h (pushedGeneratorRead a b p (MvPolynomial.C x)) =
      β (MvPolynomial.C x)
    rw [pushedGeneratorRead_C]
    exact DFunLike.congr_fun (pushedPolynomialLift_coeff a b p P hp α β h) x
  · intro j
    change pushedPolynomialLift a b p P hp α β h (pushedGeneratorRead a b p (MvPolynomial.X j)) =
      β (MvPolynomial.X j)
    rw [pushedGeneratorRead_X]
    have e := DFunLike.congr_fun h (MvPolynomial.X j)
    change α (p (MvPolynomial.X j)) = β (MvPolynomial.map s (MvPolynomial.X j)) at e
    rw [MvPolynomial.map_X] at e
    exact (DFunLike.congr_fun (pushedPolynomialLift_left a b p P hp α β h) (p (MvPolynomial.X j))).trans e

include P hp in
theorem pushedPolynomialRead_isPushout :
    IsPushout (CommRingCat.ofHom p) (CommRingCat.ofHom (MvPolynomial.map s))
      (CommRingCat.ofHom a) (CommRingCat.ofHom (pushedGeneratorRead a b p)) := by
  let D : OriginalRawPushoutWitness p (MvPolynomial.map s) a (pushedGeneratorRead a b p) :=
    { square := (pushedGeneratorRead_old a b p P hp).symm
      desc := fun _ _ α β h => pushedPolynomialLift a b p P hp α β h
      desc_left := fun _ _ α β h => pushedPolynomialLift_left a b p P hp α β h
      desc_right := fun _ _ α β h => pushedPolynomialLift_right a b p P hp α β h
      desc_unique := by
        intro T _ α β h k hL hR
        have hh : CommRingCat.ofHom k = CommRingCat.ofHom (pushedPolynomialLift a b p P hp α β h) := by
          apply P.hom_ext
          · exact CommRingCat.hom_ext (hL.trans (pushedPolynomialLift_left a b p P hp α β h).symm)
          · apply CommRingCat.hom_ext
            apply RingHom.ext
            intro x
            have hg := DFunLike.congr_fun hR (MvPolynomial.C x)
            change k (pushedGeneratorRead a b p (MvPolynomial.C x)) = β (MvPolynomial.C x) at hg
            rw [pushedGeneratorRead_C] at hg
            exact hg.trans (DFunLike.congr_fun (pushedPolynomialLift_coeff a b p P hp α β h) x).symm
        exact congrArg (fun z => z.hom) hh }
  exact D.isPushout

#print axioms pushedPolynomialRead_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiniteGeneratorsPushout
