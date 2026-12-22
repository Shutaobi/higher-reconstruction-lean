import D5ActualPublishedLiteralTimeUnitOriginalWindows

/-! The specified old-to-completed section unit induces a unique
linear arrow on the actual published singleton from each chosen
relative section unit into an arbitrary target. This is the first
local part of the global adjunction test, before realizing the
linear arrows as sheaf morphisms or gluing them. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedIndependentArc HROriginalPublishedIndependentCompleted

universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
local notation "f₀" => publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi

theorem nativeD5PublishedOldToCompleted_uniqueSingletonUnitLift
    {U : (independentOldRawScheme K).Modules}
    {T P : (publishedIndependentCompleted K c i hi).Modules}
    (η : NativeActualRelativeSectionUnit f₀ U T)
    (ξ : NativeActualRelativeSectionUnit f₀ U P)
    (a : Fin 6) (hη : η.IsActualAffineBaseChange (nativeD5IndependentOldOrderedAtlas K a)) :
    let W := nativeD5IndependentOldOrderedAtlas K a
    let V := f₀ ⁻¹ᵁ W
    ∃! L : chartSections V T →ₗ[chartRing V] chartSections V P,
      ∀ x : chartSections W U, L (η.nat.app (op W) x) = ξ.nat.app (op W) x := by
  let f : (publishedIndependentCompleted K c i hi) ⟶ independentOldRawScheme K := f₀
  let W := nativeD5IndependentOldOrderedAtlas K a
  let V := f ⁻¹ᵁ W
  let R : CommRingCat.{u} := (independentOldRawScheme K).presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing f W
  let M := chartSections V T
  let N := chartSections V P
  let q : R →+* D := (f.app W).hom
  letI : Algebra R D := q.toAlgebra
  letI : Module R M := Module.compHom M q
  letI : Module R N := Module.compHom N q
  letI : IsScalarTower R D M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R D N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have tensor : IsBaseChange D (η.sectionAt W) := hη
  let L : M →ₗ[D] N := tensor.lift (ξ.sectionAt W)
  have read (x : chartSections W U) : L (η.nat.app (op W) x) = ξ.nat.app (op W) x :=
    tensor.lift_eq (ξ.sectionAt W) x
  change ∃! F : M →ₗ[D] N,
    ∀ x : chartSections W U, F (η.nat.app (op W) x) = ξ.nat.app (op W) x
  refine ⟨L, read, ?_⟩
  intro G hG
  exact tensor.algHom_ext G L (fun x => (hG x).trans (read x).symm)

#print axioms nativeD5PublishedOldToCompleted_uniqueSingletonUnitLift
end HigherReconstruction.D5ActualAffine
end
