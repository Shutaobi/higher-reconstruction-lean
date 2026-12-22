import D5ActualRelativePullOriginalFreeSplit
import D5ActualSameOriginalAffinePullbackUniqueness

/-! On every actual inverse open, the unique sheaf comparison of the
two real pull units is exactly the previously computed affine tensor
comparison. It carries the actual trivialization and actual projection
of the original free line, not only its global End idempotent. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₀ Vt : Y.Modules}
variable (η : NativeActualRelativeSectionUnit g U V₀)
variable (θ : NativeActualRelativeSectionUnit g U Vt)
variable (hη : η.IsCanonicalPullbackUnit) (hθ : θ.IsCanonicalPullbackUnit)

theorem canonicalComparison_hom_app_reads (S : X.Opens) (x : chartSections S U) :
    (η.canonicalComparison θ hη hθ).hom.val.app (op (g ⁻¹ᵁ S)) (η.nat.app (op S) x) =
      θ.nat.app (op S) x :=
  congrArg (fun ξ : NativeActualRelativeSectionUnit g U Vt => ξ.nat.app (op S) x)
    (η.canonicalComparison_hom_reads θ hη hθ)

theorem canonicalComparison_hom_app_eq_affine (S : X.Opens)
    (s₀ : η.IsActualAffineBaseChange S) (st : θ.IsActualAffineBaseChange S) :
    ((η.canonicalComparison θ hη hθ).hom.val.app (op (g ⁻¹ᵁ S))).hom =
      (actualSameOriginalAffinePullbackIso S η θ s₀ st).toLinearMap :=
  actualSameOriginalAffinePullbackIso_unique S η θ s₀ st _
    (canonicalComparison_hom_app_reads η θ hη hθ S)

theorem canonicalComparison_reads_free_inclusion
    (j : nativeStructureModule X ⟶ U) :
    η.pulledUnitInclusion j ≫ (η.canonicalComparison θ hη hθ).hom = θ.pulledUnitInclusion j := by
  apply nativeActualUnitArrow_eq_of_globalUnit Vt
  change (η.canonicalComparison θ hη hθ).hom.val.app (op (g ⁻¹ᵁ (⊤ : X.Opens)))
    ((η.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ (⊤ : X.Opens)))
      (1 : chartRing (g ⁻¹ᵁ (⊤ : X.Opens)))) =
    (θ.pulledUnitInclusion j).val.app (op (g ⁻¹ᵁ (⊤ : X.Opens)))
      (1 : chartRing (g ⁻¹ᵁ (⊤ : X.Opens)))
  rw [η.pulledUnitInclusion_reads_one j (⊤ : X.Opens),
    θ.pulledUnitInclusion_reads_one j (⊤ : X.Opens)]
  exact canonicalComparison_hom_app_reads η θ hη hθ ⊤
    (j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens)))

theorem canonicalComparison_reads_free_projection
    (p : U ⟶ nativeStructureModule X) :
    (η.canonicalComparison θ hη hθ).hom ≫ θ.pullOriginalFreeProjection hθ p =
      η.pullOriginalFreeProjection hη p := by
  apply (hη (nativeStructureModule Y)).1
  change η.postcompose ((η.canonicalComparison θ hη hθ).hom ≫ θ.pullOriginalFreeProjection hθ p) =
    η.postcompose (η.pullOriginalFreeProjection hη p)
  rw [postcompose_comp, η.canonicalComparison_hom_reads θ hη hθ]
  let r := (nativeActualRelativeStructureUnit g).precomposeOriginalModule p
  exact (θ.fromCanonical_reads r hθ).trans (η.fromCanonical_reads r hη).symm

#print axioms canonicalComparison_hom_app_eq_affine
#print axioms canonicalComparison_reads_free_inclusion
#print axioms canonicalComparison_reads_free_projection
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
