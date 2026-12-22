import D5ActualPublishedCentralSameBundleFibre
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! On two actual faces of the published completed atlas, the finite
free parent of a retract of sections is transported by the literal
structure-ring maps. Matrix compression commutes with that face and
the genuine central cut. This does not construct the affine bundle
unit on the closed fibre or assert global End base change. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
universe u v

private theorem finiteParent_end_sandwich
    {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M]
    {I : Type v} [Fintype I] [DecidableEq I]
    (j : M →ₗ[A] (I → A)) (p : (I → A) →ₗ[A] M)
    (split : ∀ x, p (j x) = x) (f : Module.End A M) :
    let e := LinearMap.toMatrix' (j.comp p)
    let d := LinearMap.toMatrix' (j.comp (f.comp p))
    e * d * e = d := by
  let E : Module.End A (I → A) := j.comp p
  let D : Module.End A (I → A) := j.comp (f.comp p)
  have h : (E.comp D).comp E = D := by
    apply LinearMap.ext
    intro x
    change j (p (j (f (p (j (p x)))))) = j (f (p x))
    rw [split, split]
  calc
    _ = LinearMap.toMatrix' ((E.comp D).comp E) := by
      rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp]
    _ = LinearMap.toMatrix' D := congrArg (fun g : Module.End A (I → A) => LinearMap.toMatrix' g) h

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private abbrev completedTimeFace (s : Finset (Fin 6)) :
    (publishedIndependentCompleted K c i hi).Opens :=
  nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s

private abbrev centralTimeFace (s : Finset (Fin 6)) :
    (publishedCompletedCentralSurface K c i hi).Opens :=
  (publishedCompletedCentralSurface_toGraph K c i hi) ⁻¹ᵁ completedTimeFace K c i hi s

private def completedTimeFaceLeg {s t : Finset (Fin 6)} (h : s ⊆ t) :
    completedTimeFace K c i hi t ⟶ completedTimeFace K c i hi s :=
  homOfLE (nativeAtlasFiniteIntersection_subset (nativeD5PublishedCompletedOrderedAtlas K c i hi) h)

private abbrev completedTimeFaceRestrict {s t : Finset (Fin 6)} (h : s ⊆ t) :
    chartRing (completedTimeFace K c i hi s) →+* chartRing (completedTimeFace K c i hi t) :=
  ((publishedIndependentCompleted K c i hi).presheaf.map (completedTimeFaceLeg K c i hi h).op).hom

private abbrev centralTimeFaceRestrict {s t : Finset (Fin 6)} (h : s ⊆ t) :
    chartRing (centralTimeFace K c i hi s) →+* chartRing (centralTimeFace K c i hi t) :=
  ((publishedCompletedCentralSurface K c i hi).presheaf.map
    ((Opens.map (publishedCompletedCentralSurface_toGraph K c i hi).base).map
      (completedTimeFaceLeg K c i hi h)).op).hom

private abbrev centralTimeFaceReduce (s : Finset (Fin 6)) :
    chartRing (completedTimeFace K c i hi s) →+* chartRing (centralTimeFace K c i hi s) :=
  ((publishedCompletedCentralSurface_toGraph K c i hi).app (completedTimeFace K c i hi s)).hom

theorem nativeD5PublishedCentralTimeFace_matrix_natural
    {s t : Finset (Fin 6)} (h : s ⊆ t)
    {I : Type v} [Fintype I] [DecidableEq I]
    (d : Matrix I I (chartRing (completedTimeFace K c i hi s))) :
    (centralTimeFaceRestrict K c i hi h).mapMatrix
      ((centralTimeFaceReduce K c i hi s).mapMatrix d) =
    (centralTimeFaceReduce K c i hi t).mapMatrix
      ((completedTimeFaceRestrict K c i hi h).mapMatrix d) := by
  let X := publishedIndependentCompleted K c i hi
  let Y := publishedCompletedCentralSurface K c i hi
  let W := completedTimeFace K c i hi s
  let V := completedTimeFace K c i hi t
  let g : Y ⟶ X := publishedCompletedCentralSurface_toGraph K c i hi
  let ℓ : V ⟶ W := completedTimeFaceLeg K c i hi h
  have hc :
      (centralTimeFaceReduce K c i hi t).comp (completedTimeFaceRestrict K c i hi h) =
        (centralTimeFaceRestrict K c i hi h).comp (centralTimeFaceReduce K c i hi s) :=
    congrArg (fun m : X.presheaf.obj (op W) ⟶ Y.presheaf.obj (op (g ⁻¹ᵁ V)) => m.hom)
      (g.naturality ℓ.op)
  exact congrArg (fun q : chartRing W →+* chartRing (g ⁻¹ᵁ V) => q.mapMatrix d) hc.symm

theorem nativeD5PublishedCentralTimeFace_end_compression
    {s t : Finset (Fin 6)} (h : s ⊆ t)
    (T : (publishedIndependentCompleted K c i hi).Modules)
    {I : Type v} [Fintype I] [DecidableEq I]
    (j : chartSections (completedTimeFace K c i hi s) T →ₗ[chartRing (completedTimeFace K c i hi s)]
      (I → chartRing (completedTimeFace K c i hi s)))
    (p : (I → chartRing (completedTimeFace K c i hi s)) →ₗ[chartRing (completedTimeFace K c i hi s)]
      chartSections (completedTimeFace K c i hi s) T)
    (split : ∀ x, p (j x) = x)
    (f : NativeActualEndOnOpen T (completedTimeFace K c i hi s)) :
    letI : CommRing (chartRing (completedTimeFace K c i hi s)) :=
      ((publishedIndependentCompleted K c i hi).presheaf.obj (op (completedTimeFace K c i hi s))).commRing
    let e := LinearMap.toMatrix' (j.comp p)
    let d := LinearMap.toMatrix' (j.comp (f.comp p))
    let r := (completedTimeFaceRestrict K c i hi h).mapMatrix
    (centralTimeFaceRestrict K c i hi h).mapMatrix
      ((centralTimeFaceReduce K c i hi s).mapMatrix d) =
    (centralTimeFaceReduce K c i hi t).mapMatrix (r e * r d * r e) := by
  letI : CommRing (chartRing (completedTimeFace K c i hi s)) :=
    ((publishedIndependentCompleted K c i hi).presheaf.obj (op (completedTimeFace K c i hi s))).commRing
  let e := LinearMap.toMatrix' (j.comp p)
  let d := LinearMap.toMatrix' (j.comp (f.comp p))
  let r := (completedTimeFaceRestrict K c i hi h).mapMatrix (m := I)
  let q := (centralTimeFaceReduce K c i hi t).mapMatrix (m := I)
  have hE : e * d * e = d := finiteParent_end_sandwich j p split f
  calc
    _ = q (r d) := nativeD5PublishedCentralTimeFace_matrix_natural K c i hi h d
    _ = q (r (e * d * e)) := congrArg (fun m => q (r m)) hE.symm
    _ = q (r e * r d * r e) :=
      congrArg (fun z : Matrix I I (chartRing (completedTimeFace K c i hi t)) => q z)
        ((map_mul r (e * d) e).trans
          (congrArg (fun z : Matrix I I (chartRing (completedTimeFace K c i hi t)) => z * r e)
            (map_mul r e d)))

#print axioms nativeD5PublishedCentralTimeFace_matrix_natural
#print axioms nativeD5PublishedCentralTimeFace_end_compression
end HigherReconstruction.D5ActualAffine
end
