import HROriginalKMNativeSpecPushout
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-! Polynomial generators survive a specified ring base change. The
proof uses the given commutative ring pushout itself: both actual legs
factor through the image of the candidate generating polynomial map,
so its image subring is the whole given target. No tensor model is
substituted and no flatness is used. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiniteGeneratorsPushout
universe u
variable {R A B Q : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing Q]
variable {I : Type} (a : A →+* Q) (b : B →+* Q) (p : MvPolynomial I R →+* A)

def pushedGeneratorRead : MvPolynomial I B →+* Q :=
  MvPolynomial.eval₂Hom b (fun j => a (p (MvPolynomial.X j)))

theorem pushedGeneratorRead_C (t : B) : pushedGeneratorRead a b p (MvPolynomial.C t) = b t :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem pushedGeneratorRead_X (j : I) : pushedGeneratorRead a b p (MvPolynomial.X j) = a (p (MvPolynomial.X j)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

variable {q : R →+* A} {s : R →+* B}
variable (P : IsPushout (CommRingCat.ofHom q) (CommRingCat.ofHom s)
    (CommRingCat.ofHom a) (CommRingCat.ofHom b))
variable (hp : p.comp MvPolynomial.C = q)

include P hp in
theorem pushedGeneratorRead_old :
    (pushedGeneratorRead a b p).comp (MvPolynomial.map s) = a.comp p := by
  have h : a.comp q = b.comp s := congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of Q => g.hom) P.w
  apply MvPolynomial.ringHom_ext
  · intro t
    change pushedGeneratorRead a b p (MvPolynomial.map s (MvPolynomial.C t)) =
      a (p (MvPolynomial.C t))
    rw [MvPolynomial.map_C, pushedGeneratorRead_C]
    exact (DFunLike.congr_fun h t).symm.trans
      (congrArg a (DFunLike.congr_fun hp t).symm)
  · intro j
    change pushedGeneratorRead a b p (MvPolynomial.map s (MvPolynomial.X j)) = a (p (MvPolynomial.X j))
    rw [MvPolynomial.map_X, pushedGeneratorRead_X]

include P hp in
theorem pushedGeneratorRead_surj (hsurj : Function.Surjective p) :
    Function.Surjective (pushedGeneratorRead a b p) := by
  let H : Subring Q := (pushedGeneratorRead a b p).range
  have ha : ∀ x, a x ∈ H := by
    intro x
    obtain ⟨z, rfl⟩ := hsurj x
    exact ⟨MvPolynomial.map s z, DFunLike.congr_fun (pushedGeneratorRead_old a b p P hp) z⟩
  have hb : ∀ x, b x ∈ H := by
    intro x
    exact ⟨MvPolynomial.C x, pushedGeneratorRead_C a b p x⟩
  let α := CommRingCat.ofHom (a.codRestrict H ha)
  let β := CommRingCat.ofHom (b.codRestrict H hb)
  have hab : CommRingCat.ofHom q ≫ α = CommRingCat.ofHom s ≫ β := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of Q => g.hom) P.w) x
  let g := P.desc α β hab
  let ι := CommRingCat.ofHom H.subtype
  have hα : α ≫ ι = CommRingCat.ofHom a := rfl
  have hβ : β ≫ ι = CommRingCat.ofHom b := rfl
  have hid : g ≫ ι = 𝟙 (CommRingCat.of Q) := by
    apply P.hom_ext
    · rw [← Category.assoc, show CommRingCat.ofHom a ≫ g = α from P.inl_desc α β hab, hα, Category.comp_id]
    · rw [← Category.assoc, show CommRingCat.ofHom b ≫ g = β from P.inr_desc α β hab, hβ, Category.comp_id]
  intro z
  have hz : (g.hom z : Q) = z := DFunLike.congr_fun (congrArg (fun k => k.hom) hid) z
  change z ∈ H
  rw [← hz]
  exact (g.hom z).property

#print axioms pushedGeneratorRead_C
#print axioms pushedGeneratorRead_X
#print axioms pushedGeneratorRead_old
#print axioms pushedGeneratorRead_surj
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMFiniteGeneratorsPushout
