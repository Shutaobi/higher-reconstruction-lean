import HigherReconstruction.PaperJoins.Sec081ActualOriginalElementaryGeometryAndContact
import HigherReconstruction.PaperJoins.Sec081ActualOriginalClosedReducedD5Configuration
import HigherReconstruction.PaperJoins.Sec081ActualCompletedProjectiveFactor

/-! The common geometric certificate for the same literal original f_c on
each side of the eventual algebra statement. The relative product
certificate is equivalent to ordinary projectivity by the usual Segre
closed immersion. It is explicitly not yet a crepancy verification or the
actual completed transverse section identification. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedCompletedAmbient HROriginalPublishedIndependentCompleted
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFactor
open HROriginalKMClosedVSpecialization
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def ActualOriginal81ProjectiveFactorization : Prop :=
    ∃ (A : Scheme.{u})
      (j : publishedIndependentCompleted K c i hi ⟶ A)
      (π : A ⟶ lineBase (Local.BaseRing c))
      (g : P1Slot → (A ⟶ markedP1 (Local.BaseRing c))),
      j ≫ π = publishedIndependentCompletedContraction K c i hi ∧
      Topology.IsClosedEmbedding j.base ∧
      (∀ x, Function.Surjective (j.stalkMap x).hom) ∧
      (∀ q, g q ≫ lineToBase (Local.BaseRing c) = π) ∧
      (∀ (W : Scheme.{u}) (p : W ⟶ lineBase (Local.BaseRing c))
        (f : P1Slot → (W ⟶ markedP1 (Local.BaseRing c))),
        (∀ q, f q ≫ lineToBase (Local.BaseRing c) = p) →
        ∃! l : W ⟶ A, l ≫ π = p ∧ ∀ q, l ≫ g q = f q)

/-- Combine exact target/regularity/dimension/birational and complete marked
D5 configuration with the closed standard-relative-product embedding. All
fields refer to the same original f_c, not to unrelated model witnesses. -/
structure ActualOriginal81GeometryBeforeCrepancy : Prop where
  elementary : ActualOriginal81ElementaryGeometry K c i hi
  projective : ActualOriginal81ProjectiveFactorization K c i hi
  closedD5 : ActualOriginal81ClosedD5Configuration K c i hi

theorem actualOriginal81GeometryBeforeCrepancy
    (h : Original81NamedElementaryGeometryInputs K) :
    ActualOriginal81GeometryBeforeCrepancy K c i hi :=
  ⟨actualOriginal81ElementaryGeometry_from_named K c i hi h,
    actualCompletedContraction_closedFiveLineFactorization81 K c i hi,
    actualOriginal81ClosedD5Configuration K c i hi⟩

#print axioms actualOriginal81GeometryBeforeCrepancy
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
