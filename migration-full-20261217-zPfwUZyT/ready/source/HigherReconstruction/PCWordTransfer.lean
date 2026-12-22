import HigherReconstruction.PCWordIso
import HigherReconstruction.PCWordDiff

/-!
# Comparison with the actual algebraic h-adjunction

This is an all-degree comparison of the underlying k-complexes, with
source literally the homogeneous pieces of HAdjoin.Q. The target is
the completed tensor-word complex with augmentation Λ, not a formal
placeholder for such a complex.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HigherReconstruction.HAdjoin
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
open HigherReconstruction.CompletedBarFiniteAdic
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) {Λ : Type u}
  [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  (X : Data k Λ)

local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B

variable (hc : Function.Bijective (scalar R X))

abbrev Weight (n : ℕ) := ↥(X.piece n)

theorem normal_chain (n : ℕ) (x : W (n+1)) :
    normal R X hc n (ordinaryD R X n x) = X.down n (normal R X hc (n+1) x) :=
  Subtype.ext (d_encode R X n x).symm

theorem inverse_chain (n : ℕ) (x : Weight X (n+1)) :
    (normal R X hc n).symm (X.down n x) =
      ordinaryD R X n ((normal R X hc (n+1)).symm x) := by
  apply (normal R X hc n).injective
  rw [LinearEquiv.apply_symm_apply,normal_chain,LinearEquiv.apply_symm_apply]

variable (I : Ideal R)

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000

abbrev Finished := Append.Term Λ (TwoK k R (N R X) (M R X) I)

scoped instance (priority := high) finished_add (n : ℕ) : AddCommGroup (Finished R X I n) :=
  Append.additive Λ (TwoK k R (N R X) (M R X) I) n

scoped instance (priority := high) finished_mod (n : ℕ) : Module k (Finished R X I n) :=
  Append.scalar Λ (TwoK k R (N R X) (M R X) I) n

section Complete
variable [IsAdicComplete I Λ]

abbrev completedD :=
  Append.differential (completedFaces k R (N R X) (M R X) I) (Pairing.extended k I (pairing R X))

theorem completedD_sq (n : ℕ) (x : Finished R X I (n+2)) :
    completedD R X I n (completedD R X I (n+1) x) = 0 :=
  Pairing.completed_sq k I (pairing R X) n x

def wordMap : ChainMap (Weight X) (Finished R X I) X.down (completedD R X I) where
  f n := ((map R X I).f n).comp (normal R X hc n).symm.toLinearMap
  comm n x := by
    change (map R X I).f n ((normal R X hc n).symm (X.down n x)) = _
    rw [inverse_chain]
    exact (map R X I).comm n _

theorem wordMap_normal (n : ℕ) (x : W n) :
    (wordMap R X hc I).f n (normal R X hc n x) = (map R X I).f n x := by
  change (map R X I).f n ((normal R X hc n).symm (normal R X hc n x)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem wordMap_zero (a : Λ) :
    (wordMap R X hc I).f 0 ⟨X.i a,X.i_mem a⟩ = a :=
  wordMap_normal R X hc I 0 a

theorem wordMap_positive (q : ℕ) (x : B q) :
    (wordMap R X hc I).f (q+1) (normal R X hc (q+1) x) =
      barCompletion k R (N R X) (M R X) I q x :=
  wordMap_normal R X hc I (q+1) x

theorem wordMap_h :
    (wordMap R X hc I).f 1 ⟨X.hc,X.h_mem⟩ = barCompletion k R (N R X) (M R X) I 0 (generator R X) := by
  have he : (⟨X.hc,X.h_mem⟩ : Weight X 1) = normal R X hc 1 (generator R X) :=
    Subtype.ext (normal_h R X hc).symm
  rw [he,wordMap_positive]

variable [IsNoetherianRing R] [Module.Finite R Λ]
  [FiniteDimensional k (R ⧸ I)] [IsAdicComplete I R]

theorem wordMap_cone (hI : I ≤ Ideal.jacobson ⊥) :
    Acyclic (Cone (Weight X) (Finished R X I)) (coneD (wordMap R X hc I)) :=
  Transfer.cone_transfer (map R X I) (wordMap R X hc I)
    (fun n => (normal R X hc n).toAddEquiv) (fun n => AddEquiv.refl (Finished R X I n))
    (normal_chain R X hc) (fun _ _ => rfl)
    (fun n x => (wordMap_normal R X hc I n x).symm)
    (Pairing.comparison_acyclic k I (pairing R X) hI)

theorem wordMap_iso (hI : I ≤ Ideal.jacobson ⊥) (n : ℕ) :
    Function.Bijective (cohomMap (wordMap R X hc I) n) :=
  cohom_bijective_of_cone _ (wordMap_cone R X hc I hI) n

end Complete

theorem local_word_comparison [IsNoetherianRing R] [Module.Finite R Λ] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)] (n : ℕ) :
    letI := finite_complete (IsLocalRing.maximalIdeal R) Λ (IsLocalRing.maximalIdeal_le_jacobson _)
    Function.Bijective (cohomMap (wordMap R X hc (IsLocalRing.maximalIdeal R)) n) := by
  letI := finite_complete (IsLocalRing.maximalIdeal R) Λ (IsLocalRing.maximalIdeal_le_jacobson _)
  exact wordMap_iso R X hc _ (IsLocalRing.maximalIdeal_le_jacobson _) n

#print axioms normal_chain
#print axioms inverse_chain
#print axioms completedD_sq
#print axioms wordMap_zero
#print axioms wordMap_positive
#print axioms wordMap_h
#print axioms wordMap_cone
#print axioms local_word_comparison
end HigherReconstruction.PCTensor.Words
