import HigherReconstruction.GZEndBasic
import HigherReconstruction.GZLiteralFullPresentation
/-! # Split augmented adic data on the chosen original Λ=End_R(R×M)
This builds the literal input to the cited pseudocompact CY theorems,
not their dualizing bimodule or their weak equivalence conclusion. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Joint PCDual.Ordinary PCDual.GZ.AdicRadical
open CompletedBarAdicTower CompletedBarFiniteAdic
open scoped Classical BigOperators
universe u
variable {k R M V : Type u} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Fintype V] {N : V → Type u} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (a : M ≃ₗ[R] ∀ i, N i)
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 9500
local notation "Λ" => Module.End R (R × M)
local notation "𝓂" => IsLocalRing.maximalIdeal R

structure EndAugmented where
  i : (Option V → k) →ₐ[k] Λ
  π : Λ →ₐ[k] (Option V → k)
  section_law : Function.LeftInverse π i
  kernel : RingHom.ker π.toRingHom = radical Λ
  vertex : ∀ j, i (Pi.single j 1) = endMark a j
  free : i (Pi.single none 1) = ((C R M).data k).e
  continuous_π : @Continuous _ _ (PCTensor.adicBasis 𝓂 Λ).topology ⊥ π
  topology_eq : (PCTensor.adicBasis 𝓂 Λ).topology = (radBasis R Λ).topology
  complete : IsAdicComplete 𝓂 Λ
  finite_quotients : ∀ n, FiniteDimensional k (actualJet R Λ 𝓂 n)

def end_residue_finite (res : Function.Surjective
    (algebraMap k (R ⧸ IsLocalRing.maximalIdeal R))) :
    FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R) :=
  Module.Finite.of_surjective (Algebra.linearMap k (R ⧸ IsLocalRing.maximalIdeal R)) res

variable (res : Function.Surjective (algebraMap k (R ⧸ IsLocalRing.maximalIdeal R)))

def end_augmentation (roots : HHPrimitive.Block.RootCondition k)
    (f : MarkedFactors (k:=k) (endMark a)) : EndAugmented (k:=k) a := by
  letI := end_residue_finite res
  letI : IsAdicComplete 𝓂 Λ := finite_complete 𝓂 Λ (maximalIdeal_le_jacobson _)
  let s := f.first (R:=R) roots
  let i := splitIn (k:=k) (endMark a) (endMark_total a) (endMark_idem a)
    (fun _ _ h => endMark_orth a h)
  let p := augmentation 𝓂 s
  have mk (j : Option V) : i (Pi.single j 1) = endMark a j := by
    change (∑ l, (Pi.single j (1:k) : Option V → k) l • endMark a l) = endMark a j
    simp [Pi.single_apply]
  refine ⟨i,p,marked_section 𝓂 s _ _ (fun _ _ h => endMark_orth a h),
    aug_radical 𝓂 s,mk,?_,continuous_augmentation k R Λ (endMark a) s,
    same_topology k R Λ,inferInstance,actual_finite k R Λ 𝓂⟩
  exact mk none

/- In the exact canonical column carrier used for deletion, the same
original marked free vertex is the actual distinguished element. -/
omit [Fintype V] in
theorem end_augmentation_free_pc (D : EndAugmented (k:=k) a) :
    letI := end_residue_finite res
    (Canonical.presentation R ((C R M).data k)).E (D.i (Pi.single none 1)) =
      (Canonical.start R ((C R M).data k)).data.e := by
  letI := end_residue_finite res
  rw [D.free]
  exact (Canonical.presentation R ((C R M).data k)).vertex

#print axioms end_augmentation
#print axioms end_augmentation_free_pc
end HigherReconstruction.FiniteQuotient.Recognition

