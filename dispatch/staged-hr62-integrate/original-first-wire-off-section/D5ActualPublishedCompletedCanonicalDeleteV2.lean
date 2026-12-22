import D5ActualPublishedCompletedStableFromDeletion
import D5ActualOriginalFreeDiagonalColumn
import HigherReconstruction.GKCanonical

/-! With pushforward of End bijective, take the *canonical* two-sided
quotient of the actual completed End by the literal original free
projector. Its inverse from the same Γ(p) stable complement reads
the original quotient image by clipping the original section action. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending
open HigherReconstruction.FiniteQuotient HigherReconstruction.FiniteQuotient.Standard
open HROriginalPublishedIndependentCompleted
universe u

private abbrev nativeCanonicalDeleteRing {Λ : Type u} [Ring Λ] (e : Λ) : Ring (DeleteAt e) :=
  Ideal.Quotient.ring (byVertex e)

private abbrev nativeCanonicalDeleteBase (R : Type u) [CommRing R]
    {Λ : Type u} [Ring Λ] [Algebra R Λ] (e : Λ) : Algebra R (DeleteAt e) :=
  inferInstance

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
  (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
  (split : j ≫ p = 𝟙 _)

local notation "R₀" => Local.BaseRing c
local notation "a₀" => nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
local notation "e₀" => End.of (p ≫ j)
local notation "A₀" => DeleteAt e₀
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j p split

def nativeD5PublishedCompletedCanonicalDeleteGround :
    letI : Ring A₀ := nativeCanonicalDeleteRing e₀
    Algebra K A₀ := by
  letI : Ring A₀ := nativeCanonicalDeleteRing e₀
  letI : Algebra R₀ (End T) := nativeActualGlobalEndBaseAlgebra a₀ T
  letI : Algebra R₀ A₀ := nativeCanonicalDeleteBase R₀ e₀
  exact Algebra.compHom A₀ (algebraMap K R₀)

def nativeD5PublishedCompletedCanonicalDeleteEquiv
    (hp : NativeD5PublishedCompletedActualEndPushBijective K c i hi T) :
    letI : Ring A₀ := nativeCanonicalDeleteRing e₀
    letI := nativeD5PublishedCompletedCanonicalDeleteGround K c i hi j p
    letI := nativeD5PublishedCompletedComplementModule K c i hi j p split
    letI := nativeD5PublishedCompletedComplementGround K c i hi j p split
    letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j p split
    Stable R₀ M₀ ≃ₐ[K] A₀ := by
  letI : Algebra R₀ (End T) := nativeActualGlobalEndBaseAlgebra a₀ T
  letI : Ring A₀ := nativeCanonicalDeleteRing e₀
  letI : Algebra R₀ A₀ := nativeCanonicalDeleteBase R₀ e₀
  letI : Algebra K A₀ := nativeD5PublishedCompletedCanonicalDeleteGround K c i hi j p
  letI : IsScalarTower K R₀ A₀ := IsScalarTower.of_algebraMap_eq
    (R := K) (S := R₀) (A := A₀) (fun _ => rfl)
  let q : End T →ₐ[R₀] A₀ := out R₀ e₀
  have hq : HigherReconstruction.BalancedModel.QuotientBy q e₀ :=
    canonical R₀ (nativeActualOriginalFreeMark_idempotent j p split)
  exact nativeD5PublishedCompletedStableComparison K c i hi j p split hp q hq

theorem nativeD5PublishedCompletedCanonicalDeleteEquiv_inv
    (hp : NativeD5PublishedCompletedActualEndPushBijective K c i hi T) (z : End T) :
    letI : Ring A₀ := nativeCanonicalDeleteRing e₀
    letI := nativeD5PublishedCompletedCanonicalDeleteGround K c i hi j p
    letI := nativeD5PublishedCompletedComplementModule K c i hi j p split
    letI := nativeD5PublishedCompletedComplementGround K c i hi j p split
    letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j p split
    (nativeD5PublishedCompletedCanonicalDeleteEquiv K c i hi j p split hp).symm
      (Ideal.Quotient.mk (byVertex e₀) z) =
    Ideal.Quotient.mk (freeIdeal R₀ M₀)
      (clip (nativeD5PublishedCompletedMarkedEndEquiv K c i hi j p split hp z)) := by
  letI : Algebra R₀ (End T) := nativeActualGlobalEndBaseAlgebra a₀ T
  letI : Ring A₀ := nativeCanonicalDeleteRing e₀
  letI : Algebra R₀ A₀ := nativeCanonicalDeleteBase R₀ e₀
  letI : Algebra K A₀ := nativeD5PublishedCompletedCanonicalDeleteGround K c i hi j p
  letI : IsScalarTower K R₀ A₀ := IsScalarTower.of_algebraMap_eq
    (R := K) (S := R₀) (A := A₀) (fun _ => rfl)
  exact nativeD5PublishedCompletedStableComparison_inv K c i hi j p split hp (out R₀ e₀)
    (canonical R₀ (nativeActualOriginalFreeMark_idempotent j p split)) z

#print axioms nativeD5PublishedCompletedCanonicalDeleteEquiv
#print axioms nativeD5PublishedCompletedCanonicalDeleteEquiv_inv
end HigherReconstruction.D5ActualAffine
end
