import D5ActualCechEndSectionFaces
import D5ActualLocalizationRegularScalar

/-! A scalar regular in the actual singleton affine section rings
remains regular on every nonempty ordered face, with the same
section homomorphism and exact localization supplied by the atlas. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
variable {B : Type u} [CommRing B]

theorem NativeActualCechLocalizedFaces.faceScalar_mul_injective
    (P : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens)) (b : B)
    (initial : ∀ j : Fin m,
      let V := nativeAtlasFiniteIntersection U {j}
      Function.Injective (fun x : X.presheaf.obj (op V) => (nativeActualOpenBaseScalar a V b : X.presheaf.obj (op V)) * x))
    (s : Finset (Fin m)) (hs : s.Nonempty) :
    let W := nativeAtlasFiniteIntersection U s
    Function.Injective (fun x : X.presheaf.obj (op W) => (nativeActualOpenBaseScalar a W b : X.presheaf.obj (op W)) * x) := by
  obtain ⟨j, hj⟩ := hs
  let f : Finset (Fin m) := {j}
  have hf : f.Nonempty := ⟨j, Finset.mem_singleton_self j⟩
  have hfS : f ⊆ s := Finset.singleton_subset_iff.mpr hj
  let V := nativeAtlasFiniteIntersection U f
  let W := nativeAtlasFiniteIntersection U s
  let i : W ≤ V := nativeAtlasFiniteIntersection_subset U hfS
  let R : CommRingCat.{u} := X.presheaf.obj (op V)
  let A : CommRingCat.{u} := X.presheaf.obj (op W)
  let q : R →+* A := (X.presheaf.map (homOfLE i).op).hom
  letI : Algebra R A := q.toAlgebra
  let S : Submonoid R := P.denominators hf hfS
  letI : IsLocalization S A := P.ringLoc hf hfS
  let v : R := nativeActualOpenBaseScalar a V b
  have h := actualLocalization_mul_injective_of_mul_injective S v (initial j)
  have hq : (algebraMap R A) v = nativeActualOpenBaseScalar a W b :=
    nativeActualOpenBaseScalar_face a V W i b
  rw [hq] at h
  exact h

#print axioms NativeActualCechLocalizedFaces.faceScalar_mul_injective
end HigherReconstruction.D5ActualAffine
end
