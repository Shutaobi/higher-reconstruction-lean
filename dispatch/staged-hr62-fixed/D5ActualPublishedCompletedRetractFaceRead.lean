import D5ActualPublishedCompletedCechFaces
import D5ActualLocalizedScalarMap
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Transport a specified finite-free retract of sections of the same
completed bundle across one actual nonempty Fin6 face inclusion. The
free parent changes by the literal ring restriction and the summand
by the literal T restriction. This is not a unit for the central cut. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
open scoped TensorProduct
universe u v

private theorem finiteParentRetract_transport
    {R D M N : Type u} [CommRing R] [CommRing D] [Algebra R D]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module D N] [Module R N] [IsScalarTower R D N]
    {I : Type v} [Fintype I] [DecidableEq I]
    (r : M →ₗ[R] N) (hr : IsBaseChange D r)
    (j : M →ₗ[R] (I → R)) (p : (I → R) →ₗ[R] M) (split : ∀ x, p (j x) = x) :
    ∃ (j' : N →ₗ[D] (I → D)) (p' : (I → D) →ₗ[D] N),
      (∀ y, p' (j' y) = y) ∧
      (∀ x : M, j' (r x) = fun a => algebraMap R D (j x a)) ∧
      (∀ w : I → R, p' (fun a => algebraMap R D (w a)) = r (p w)) := by
  let F : (I → R) →ₗ[R] (I → D) :=
    LinearMap.pi (fun a : I => (Algebra.linearMap R D).comp (LinearMap.proj a))
  have hF : IsBaseChange D F := by
    refine IsBaseChange.of_equiv (TensorProduct.piScalarRight R D D I) ?_
    intro x
    rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    funext a
    exact (Algebra.algebraMap_eq_smul_one (x a)).symm
  let J : N →ₗ[D] (I → D) := hr.lift (F.comp j)
  let P : (I → D) →ₗ[D] N := hF.lift (r.comp p)
  have hJ (x : M) : J (r x) = F (j x) := hr.lift_eq (F.comp j) x
  have hP (w : I → R) : P (F w) = r (p w) := hF.lift_eq (r.comp p) w
  have hS : P.comp J = LinearMap.id := by
    refine hr.algHom_ext _ _ ?_
    intro x
    change P (J (r x)) = r x
    exact (congrArg (fun w : I → D => P w) (hJ x)).trans
      ((hP (j x)).trans (congrArg (fun m : M => r m) (split x)))
  exact ⟨J, P, LinearMap.congr_fun hS, hJ, hP⟩

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedFace_retract_reads_same_bundle
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t)
    {I : Type v} [Fintype I] [DecidableEq I] :
    let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let W := nativeAtlasFiniteIntersection U s
    let V := nativeAtlasFiniteIntersection U t
    let hv := nativeAtlasFiniteIntersection_subset U h
    let R := chartRing W
    let D := chartRing V
    let r := nativeActualSectionsRestriction W V hv T
    let q := nativeActualOpenRingRestriction W V hv
    ∀ (j : chartSections W T →ₗ[R] (I → R)) (p : (I → R) →ₗ[R] chartSections W T),
      (∀ x, p (j x) = x) →
      ∃ (j' : chartSections V T →ₗ[D] (I → D)) (p' : (I → D) →ₗ[D] chartSections V T),
        (∀ y, p' (j' y) = y) ∧
        (∀ x : chartSections W T, j' (r x) = fun a => q (j x a)) ∧
        (∀ w : I → R, p' (fun a => q (w a)) = r (p w)) := by
  let X := publishedIndependentCompleted K c i hi
  let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let W := nativeAtlasFiniteIntersection U s
  let V := nativeAtlasFiniteIntersection U t
  let hv := nativeAtlasFiniteIntersection_subset U h
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := X.presheaf.obj (op V)
  letI : Algebra R D := (X.presheaf.map (homOfLE hv).op).hom.toAlgebra
  letI : Module R (chartSections V T) := nativeActualSectionModule W V hv T
  letI : IsScalarTower R D (chartSections V T) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let r : chartSections W T →ₗ[R] chartSections V T := nativeActualSectionsRestriction W V hv T
  let P := nativeD5PublishedCompletedCechFaces K c i hi T hT
  have hr : IsBaseChange D r :=
    nativeActualSections_baseChange_ofLocalization T W V hv (P.denominators hs h)
      (P.ringLoc hs h) (P.modLoc hs h)
  intro j p split
  obtain ⟨j',p',split',hJ,hP⟩ := finiteParentRetract_transport r hr j p split
  exact ⟨j',p',split',hJ,hP⟩

#print axioms nativeD5PublishedCompletedFace_retract_reads_same_bundle
end HigherReconstruction.D5ActualAffine
end
