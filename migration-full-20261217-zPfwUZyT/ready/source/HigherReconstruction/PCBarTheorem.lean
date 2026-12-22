import HigherReconstruction.PCBarField
import HigherReconstruction.PCResolutions
import HigherReconstruction.PCSmallJets

/-!
# The left vertical arrow in the comparison-of-cones diagram (§6.1)

For finite R-modules over a Noetherian I-complete ring with finite k-jet
R/I and I in the Jacobson radical, completing each coefficient of the
two-sided bar induces a k-linear isomorphism on the actual cohomology
quotients in every degree. No cone acyclicity, resolution or comparison
theorem is a parameter. The algebraic R-tensor occurs in cone_tensor;
the identification of the induced map is induced_comparison.

This file concerns the left vertical arrow. No dg-algebra multiplication
on the idempotent-quotient cone is defined by this theorem.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.CompletedBarSplitCoordinates
open scoped TensorProduct
universe u
variable (k R N M : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
  [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
variable (I : Ideal R)

open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
open HigherReconstruction.CompletedBarFiniteAdic
open HigherReconstruction.CompletedBarFiniteRingJets
open HigherReconstruction.CompletedBarFiniteModuleJets
attribute [local instance] lastModule scalarOrdinary scalarCompleted finiteLabels

variable [IsNoetherianRing R] [IsAdicComplete I R]

section AbstractJets
variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)]
  [IsAdicComplete I N] [IsAdicComplete I M] [Module.FinitePresentation R M]

theorem jet_cone :
    Acyclic (Cone (Two k R N M) (JetComplex k R N M I)) (coneD (jetMap k R N M I)) :=
  Transfer.cone_transfer (afterTensor k R N M I) (jetMap k R N M I)
    (fun q => (cancel k R N M q).toAddEquiv)
    (fun q => (ordinaryTwo k R N M I q).toAddEquiv)
    (fun q x => (cancel_chain k R N M q x).symm)
    (fun q x => (tensor_diff k R N M I q x).symm)
    (induced_comparison k R N M I) (cone_tensor k R N M I)

end AbstractJets

section FiniteBase
variable [Module.Finite R N] [Module.Finite R M] [FiniteDimensional k (R ⧸ I)]

theorem comparison_cone (hI : I ≤ Ideal.jacobson ⊥) :
    Acyclic (Cone (Two k R N M) (TwoK k R N M I)) (coneD (barMap k R N M I)) := by
  letI : ∀ i, FiniteDimensional k (RingQuot R I i) := finite_ring_jets I
  letI := finite_dimensional_module_quotient k R N I
  letI := finite_complete I N hI
  letI := finite_complete I M hI
  letI := Module.finitePresentation_of_finite R M
  exact cone_from_jets k R N M I (jet_cone k R N M I)

theorem comparison_bijective (hI : I ≤ Ideal.jacobson ⊥) (q : ℕ) :
    Function.Bijective (cohomMap (barMap k R N M I) q) :=
  cohom_bijective_of_cone (barMap k R N M I) (comparison_cone k R N M I hI) q

def barCohomologyEquiv (hI : I ≤ Ideal.jacobson ⊥) (q : ℕ) :
    H (C:=Two k R N M) (d:=diff k R N M) q ≃ₗ[k]
      H (C:=TwoK k R N M I) (d:=completedFaces k R N M I) q :=
  LinearEquiv.ofBijective (cohomMap (barMap k R N M I) q) (comparison_bijective k R N M I hI q)

theorem equiv_on_cycles (hI : I ≤ Ideal.jacobson ⊥) (q : ℕ)
    (z : cycles (C:=Two k R N M) (d:=diff k R N M) q) :
    barCohomologyEquiv k R N M I hI q (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (cyclesMap (barMap k R N M I) q z) := rfl
end FiniteBase

theorem local_comparison [Module.Finite R N] [Module.Finite R M] [IsLocalRing R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (q : ℕ) :
    Function.Bijective (cohomMap (barMap k R N M (IsLocalRing.maximalIdeal R)) q) :=
  comparison_bijective k R N M _ (IsLocalRing.maximalIdeal_le_jacobson _) q

#print axioms jet_cone
#print axioms comparison_cone
#print axioms comparison_bijective
#print axioms barCohomologyEquiv
#print axioms equiv_on_cycles
#print axioms local_comparison
end HigherReconstruction.PCTensor.Bar

