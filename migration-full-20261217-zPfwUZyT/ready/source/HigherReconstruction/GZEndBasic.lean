import HigherReconstruction.GZEndMarking
import HigherReconstruction.GZSplitDivision
import HigherReconstruction.NBMin

/-! # Split augmentation of the literal End ring from marked KS factors
The standard semiperfect/Krull–Schmidt quotient identification supplies
the factors and the diagonal identities. Their finite-dimensionality
and splitting over k are proved here using the actual first jet. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
open CompletedBarFiniteAdic CompletedBarAdicTower FiniteQuotient
open scoped Classical BigOperators
universe u
variable {k R A V : Type u} [Field k] [CommRing R] [kR : Algebra k R]
    [Ring A] [Algebra k A] [rA : Algebra R A] [tower : IsScalarTower k R A]
    [rLocal : IsLocalRing R] [rNoeth : IsNoetherianRing R] [aFinite : Module.Finite R A]
    [resFinite : FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
    [rComplete : IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Fintype V]
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6000
local notation "𝓂" => IsLocalRing.maximalIdeal R

include kR rA tower rLocal rNoeth aFinite resFinite rComplete in
theorem finite_rad_quotient : Module.Finite k (A ⧸ radical A) := by
  letI : IsAdicComplete 𝓂 A := finite_complete 𝓂 A (IsLocalRing.maximalIdeal_le_jacobson _)
  letI : FiniteDimensional k (actualJet R A 𝓂 1) := actual_finite k R A 𝓂 1
  let q : actualJet R A 𝓂 1 →ₐ[k] (A ⧸ radical A) :=
    Ideal.Quotient.liftₐ (jetIdeal 𝓂 1) (Ideal.Quotient.mkₐ k (radical A))
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (jet_inclusion 𝓂 hx))
  have onto : Function.Surjective q := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (radical A) x
    exact ⟨actualReduction k R A 𝓂 1 y,rfl⟩
  exact Module.Finite.of_surjective q.toLinearMap onto

/-- Exactly the standard marked split-into-division-rings result before
the residue division rings are identified with k. An isomorphism after
deleting e, or Morita equivalence, cannot supply this datum. -/
structure MarkedFactors (e : V → A) where
  D : V → Type u
  [div : ∀ i, DivisionRing (D i)]
  [alg : ∀ i, Algebra k (D i)]
  read : (A ⧸ radical A) ≃ₐ[k] ∀ i, D i
  marked : ∀ i, read ((Ideal.Quotient.mk (radical A)) (e i)) = Pi.single i 1

attribute [instance] MarkedFactors.div MarkedFactors.alg

namespace MarkedFactors
variable {e : V → A} (b : MarkedFactors (k:=k) e)

include kR rA tower rLocal rNoeth aFinite resFinite rComplete in
omit [Fintype V] in
theorem finite (i : V) : Module.Finite k (b.D i) := by
  letI : Module.Finite k (A ⧸ radical A) := finite_rad_quotient (k:=k) (R:=R) (A:=A)
  let p : (A ⧸ radical A) →ₗ[k] b.D i :=
    (LinearMap.proj i).comp b.read.toLinearMap
  apply Module.Finite.of_surjective p
  intro y
  refine ⟨b.read.symm (Pi.single i y),?_⟩
  change b.read (b.read.symm (Pi.single i y)) i = y
  simp

include kR rA tower rLocal rNoeth aFinite resFinite rComplete in
noncomputable def first (roots : HHPrimitive.Block.RootCondition k) :
    SplitFirstJet (k:=k) 𝓂 e := by
  letI : ∀ i, Module.Finite k (b.D i) := b.finite (R:=R)
  letI : IsAdicComplete 𝓂 A := finite_complete 𝓂 A (IsLocalRing.maximalIdeal_le_jacobson _)
  exact SplitFirstJet.ofBasic 𝓂 e (split_division_factors roots b.read)
    (split_division_marked roots b.read e b.marked)

end MarkedFactors

#print axioms finite_rad_quotient
#print axioms MarkedFactors.finite
#print axioms MarkedFactors.first
end HigherReconstruction.PCDual.GZ.AdicRadical

