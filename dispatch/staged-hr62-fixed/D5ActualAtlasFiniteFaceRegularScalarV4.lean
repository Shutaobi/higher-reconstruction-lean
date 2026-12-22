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

def nativeActualScalarRegularOnOpen (a : B →+* chartRing (⊤ : X.Opens)) (W : X.Opens) (b : B) : Prop :=
  let A : CommRingCat.{u} := X.presheaf.obj (op W)
  let z : A := nativeActualOpenBaseScalar a W b
  Function.Injective (fun x : A => z * x)

theorem NativeActualCechLocalizedFaces.faceScalar_mul_injective
    (P : NativeActualCechLocalizedFaces U T)
    (a : B →+* chartRing (⊤ : X.Opens)) (b : B)
    (initial : ∀ j : Fin m,
      nativeActualScalarRegularOnOpen a (nativeAtlasFiniteIntersection U {j}) b)
    (s : Finset (Fin m)) (hs : s.Nonempty) :
    nativeActualScalarRegularOnOpen a (nativeAtlasFiniteIntersection U s) b := by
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
  have hr : Function.Injective (fun x : R => v * x) := initial j
  have h := actualLocalization_mul_injective_of_mul_injective (R := R) (A := A) S v hr
  have hq : (algebraMap R A) v = nativeActualOpenBaseScalar a W b :=
    nativeActualOpenBaseScalar_face a V W i b
  rw [hq] at h
  exact h

#print axioms NativeActualCechLocalizedFaces.faceScalar_mul_injective
end HigherReconstruction.D5ActualAffine
end
