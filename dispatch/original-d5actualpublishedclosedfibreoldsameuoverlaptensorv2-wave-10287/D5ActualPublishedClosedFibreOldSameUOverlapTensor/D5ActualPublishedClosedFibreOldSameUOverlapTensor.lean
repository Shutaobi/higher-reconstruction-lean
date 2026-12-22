import D5ActualPublishedClosedFibreOldSameUJointLocalization
import D5ActualSectionsEndLocalization

/-! The ordinary affine overlap comparison for the same old U, with
a pure tensor reading as the actual old restriction multiplied by
the target old scalar. This comes from the two joint localizations,
not a postulated equivalence of finite projective modules. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedNamedFibre
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

theorem nativeD5OriginalKappaOldFiniteFace_overlapTensor
    (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
    {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t) :
    let X := independentOldRawScheme K
    let W := actualOldKappaFiniteWindow K (s.image nativeD5SixChartIndex)
    let Z := actualOldKappaFiniteWindow K (t.image nativeD5SixChartIndex)
    let l : Z ≤ W := actualOldKappaFiniteWindow_le K (Finset.image_subset_image h)
    let R : CommRingCat.{u} := X.presheaf.obj (op W)
    let D : CommRingCat.{u} := X.presheaf.obj (op Z)
    letI : Algebra R D := (X.presheaf.map (homOfLE l).op).hom.toAlgebra
    ∃ e : (D ⊗[R] chartSections W U) ≃ₗ[D] chartSections Z U,
      ∀ (a : D) (x : chartSections W U),
        e (a ⊗ₜ[R] x) = a • nativeActualSectionsRestriction W Z l U x := by
  let X := independentOldRawScheme K
  let W := actualOldKappaFiniteWindow K (s.image nativeD5SixChartIndex)
  let Z := actualOldKappaFiniteWindow K (t.image nativeD5SixChartIndex)
  let l : Z ≤ W := actualOldKappaFiniteWindow_le K (Finset.image_subset_image h)
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := X.presheaf.obj (op Z)
  let M := chartSections W U
  let N := chartSections Z U
  letI : Algebra R D := (X.presheaf.map (homOfLE l).op).hom.toAlgebra
  letI : Module R N := nativeActualSectionModule W Z l U
  letI : IsScalarTower R D N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  obtain ⟨S, ringLoc, sectionLoc⟩ := nativeD5OriginalKappaOldFiniteFace_jointLocalization K U pt hs h
  let r : M →ₗ[R] N := nativeActualSectionsRestriction W Z l U
  let S₀ : Submonoid R := S
  letI : IsLocalization S₀ D := ringLoc
  letI : IsLocalizedModule S₀ r := sectionLoc
  let e : (D ⊗[R] M) ≃ₗ[D] N := nativeSectionTensorComparison S₀ r
  change ∃ E : (D ⊗[R] M) ≃ₗ[D] N, ∀ (a : D) (x : M), E (a ⊗ₜ[R] x) = a • r x
  refine ⟨e, ?_⟩
  intro a x
  have leftSmul : a • ((1 : D) ⊗ₜ[R] x) = a ⊗ₜ[R] x := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  calc
    e (a ⊗ₜ[R] x) = e (a • ((1 : D) ⊗ₜ[R] x)) := congrArg e leftSmul.symm
    _ = a • e ((1 : D) ⊗ₜ[R] x) := map_smul e a _
    _ = _ := congrArg (fun y : N => a • y) (nativeSectionTensorComparison_one S₀ r x)

#print axioms nativeD5OriginalKappaOldFiniteFace_overlapTensor
end HigherReconstruction.D5ActualAffine
end
