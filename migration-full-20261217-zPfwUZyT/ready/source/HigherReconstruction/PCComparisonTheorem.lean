import HigherReconstruction.PCCompletedFamily
import HigherReconstruction.PCAdjoinFamily

/-!
# §6.1: the ordinary-to-completed h-adjoined algebra map

The source is the free-algebra quotient with eh=he=h. The target is
the *direct sum* of completed words, carrying the jointly continuous
multiplication in each pair of fixed degrees. The induced algebra map
is determined by Λ and h, agrees with the chain map on every piece,
commutes with parity and differentials, and induces bijections on the
actual cycle/boundary quotients. No regularity or flatness assumption
on the coefficient algebra Λ enters this argument.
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

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1800000

variable (I : Ideal R) [IsAdicComplete I Λ]
local notation "F" => Finished R X I

variable (hc : Function.Bijective (scalar R X))
local notation "μ" => multiply R X I hc
local notation "D₁" => completedD R X I
local notation "J" => lift_multiply R X I hc

local notation "S" => algebraFamily R X I hc

def morphism : FromAdjoin X S where
  f := (wordMap R X hc I).f
  unit := wordMap_one R X I hc
  mult n m x y z h := by
    have he : z = join X x y := Subtype.ext h
    subst z
    exact wordMap_mul R X I hc n m x y
  chain := (wordMap R X hc I).comm

def canonicalMap : X.Q →ₐ[k] AlgebraTotal R X I hc := (morphism R X I hc).hom

def completedH : AlgebraTotal R X I hc :=
  incl R X I hc 1 (barCompletion k R (N R X) (M R X) I 0 (generator R X))

local notation "φ" => canonicalMap R X I hc
local notation "ι" => coeff R X I hc
local notation "h₁" => completedH R X I hc

theorem image_piece (n : ℕ) (z : Weight X n) :
    φ z.val = incl R X I hc n ((wordMap R X hc I).f n z) :=
  (morphism R X I hc).hom_piece n z

theorem image_coeff (a : Λ) : φ (X.i a) = ι a :=
  (image_piece R X I hc 0 ⟨X.i a,X.i_mem a⟩).trans
    (congrArg (incl R X I hc 0) (wordMap_zero R X hc I a))

theorem image_h : φ X.hc = h₁ :=
  (image_piece R X I hc 1 ⟨X.hc,X.h_mem⟩).trans
    (congrArg (incl R X I hc 1) (wordMap_h R X hc I))

theorem image_tensor (q : ℕ) (x : B q) :
    φ (encode R X (q+1) x) =
      incl R X I hc (q+1) (barCompletion k R (N R X) (M R X) I q x) :=
  (image_piece R X I hc (q+1) (normal R X hc (q+1) x)).trans
    (congrArg (incl R X I hc (q+1)) (wordMap_positive R X hc I q x))

theorem completed_eh : ι X.e * h₁ = h₁ := by
  rw [← image_coeff,← image_h,← map_mul,X.eh]

theorem completed_he : h₁ * ι X.e = h₁ := by
  rw [← image_coeff,← image_h,← map_mul,X.he]

theorem canonical_eq_eval :
    φ = X.eval ι h₁ (completed_eh R X I hc) (completed_he R X I hc) := by
  apply X.hom_ext
  · intro a
    rw [image_coeff,X.eval_i]
  · rw [image_h,X.eval_hc]

theorem commutes_delta (z : X.Q) : (algebraFamily R X I hc).delta (φ z) = φ (X.d z) :=
  (morphism R X I hc).delta z

theorem commutes_parity (z : X.Q) : (algebraFamily R X I hc).parity (φ z) = φ (X.sign z) :=
  (morphism R X I hc).parity z

theorem completed_dh : (algebraFamily R X I hc).delta h₁ = ι X.e := by
  rw [← image_h,commutes_delta,X.d_h,image_coeff]

theorem completed_di (a : Λ) : (algebraFamily R X I hc).delta (ι a) = 0 := by
  rw [← image_coeff,commutes_delta,X.d_i,map_zero]

theorem comparison [IsNoetherianRing R] [Module.Finite R Λ]
    [FiniteDimensional k (R ⧸ I)] [IsAdicComplete I R]
    (hI : I ≤ Ideal.jacobson ⊥) :
    (∀ a, φ (X.i a) = ι a) ∧ φ X.hc = h₁ ∧
    (∀ z, (algebraFamily R X I hc).delta (φ z) = φ (X.d z)) ∧
    (∀ n (z : Weight X n), φ z.val = incl R X I hc n ((wordMap R X hc I).f n z)) ∧
    (∀ n, Function.Bijective (cohomMap (wordMap R X hc I) n)) :=
  ⟨image_coeff R X I hc,image_h R X I hc,commutes_delta R X I hc,
    image_piece R X I hc,wordMap_iso R X hc I hI⟩

section Local
omit [IsAdicComplete I Λ]
variable [IsNoetherianRing R] [Module.Finite R Λ] [IsLocalRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

local notation "𝓂" => IsLocalRing.maximalIdeal R

theorem local_dg_comparison :
    letI := finite_complete 𝓂 Λ (IsLocalRing.maximalIdeal_le_jacobson _)
    let f := canonicalMap R X 𝓂 hc
    (∀ a, f (X.i a) = coeff R X 𝓂 hc a) ∧
    f X.hc = completedH R X 𝓂 hc ∧
    (∀ z, (algebraFamily R X 𝓂 hc).delta (f z) = f (X.d z)) ∧
    (∀ n (z : Weight X n), f z.val = incl R X 𝓂 hc n ((wordMap R X hc 𝓂).f n z)) ∧
    (∀ n, Function.Bijective (cohomMap (wordMap R X hc 𝓂) n)) := by
  letI := finite_complete 𝓂 Λ (IsLocalRing.maximalIdeal_le_jacobson _)
  exact comparison R X 𝓂 hc (IsLocalRing.maximalIdeal_le_jacobson _)

end Local

#print axioms canonicalMap
#print axioms canonical_eq_eval
#print axioms image_tensor
#print axioms commutes_parity
#print axioms commutes_delta
#print axioms completed_dh
#print axioms completed_di
#print axioms local_dg_comparison
end HigherReconstruction.PCTensor.Words
