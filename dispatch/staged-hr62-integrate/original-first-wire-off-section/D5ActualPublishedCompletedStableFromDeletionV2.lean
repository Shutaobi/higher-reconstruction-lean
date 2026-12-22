import D5ActualPublishedCompletedMarkedEndEquiv
import HigherReconstruction.D5GeoStable

/-! The stable endomorphism ring of the literal completed Γ(p_c)
kernel. The actual quotient data are inputs; the comparison is
induced by deletion from the same End, not an abstract algebra
identification or a replacement complement. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.FiniteQuotient HigherReconstruction.FiniteQuotient.Standard
open HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
  (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
  (split : j ≫ p = 𝟙 _)
variable (hp : NativeD5PublishedCompletedActualEndPushBijective K c i hi T)

variable {A : Type u} [Ring A] [Algebra (Local.BaseRing c) A] [Algebra K A]
  [IsScalarTower K (Local.BaseRing c) A]
variable (q :
  let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
  End T →ₐ[Local.BaseRing c] A)
variable (hq :
  let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
  HigherReconstruction.BalancedModel.QuotientBy q (End.of (p ≫ j)))

def nativeD5PublishedCompletedStableComparison :
    let M := NativeD5PublishedCompletedMarkedComplement K c i hi j p split
    letI : Module (Local.BaseRing c) M := nativeD5PublishedCompletedComplementModule K c i hi j p split
    letI : Module K M := nativeD5PublishedCompletedComplementGround K c i hi j p split
    letI : IsScalarTower K (Local.BaseRing c) M :=
      nativeD5PublishedCompletedComplementGround_tower K c i hi j p split
    Stable (Local.BaseRing c) M ≃ₐ[K] A := by
  let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
  let M := NativeD5PublishedCompletedMarkedComplement K c i hi j p split
  letI : Module (Local.BaseRing c) M := nativeD5PublishedCompletedComplementModule K c i hi j p split
  letI : Module K M := nativeD5PublishedCompletedComplementGround K c i hi j p split
  letI : IsScalarTower K (Local.BaseRing c) M :=
    nativeD5PublishedCompletedComplementGround_tower K c i hi j p split
  exact Delete.comparison K
    (nativeD5PublishedCompletedMarkedEndEquiv K c i hi j p split hp) q hq
    (nativeD5PublishedCompletedMarkedEndEquiv_free K c i hi j p split hp)

theorem nativeD5PublishedCompletedStableComparison_inv (z : End T) :
    let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
    letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
    let M := NativeD5PublishedCompletedMarkedComplement K c i hi j p split
    letI : Module (Local.BaseRing c) M := nativeD5PublishedCompletedComplementModule K c i hi j p split
    letI : Module K M := nativeD5PublishedCompletedComplementGround K c i hi j p split
    letI : IsScalarTower K (Local.BaseRing c) M :=
      nativeD5PublishedCompletedComplementGround_tower K c i hi j p split
    (nativeD5PublishedCompletedStableComparison K c i hi j p split hp q hq).symm (q z) =
      Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M)
        (clip (nativeD5PublishedCompletedMarkedEndEquiv K c i hi j p split hp z)) := by
  let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  letI : Algebra (Local.BaseRing c) (End T) := nativeActualGlobalEndBaseAlgebra a T
  let M := NativeD5PublishedCompletedMarkedComplement K c i hi j p split
  letI : Module (Local.BaseRing c) M := nativeD5PublishedCompletedComplementModule K c i hi j p split
  letI : Module K M := nativeD5PublishedCompletedComplementGround K c i hi j p split
  letI : IsScalarTower K (Local.BaseRing c) M :=
    nativeD5PublishedCompletedComplementGround_tower K c i hi j p split
  exact Delete.comparison_inv K (nativeD5PublishedCompletedMarkedEndEquiv K c i hi j p split hp) q hq
    (nativeD5PublishedCompletedMarkedEndEquiv_free K c i hi j p split hp) z

#print axioms nativeD5PublishedCompletedStableComparison
#print axioms nativeD5PublishedCompletedStableComparison_inv
end HigherReconstruction.D5ActualAffine
end
