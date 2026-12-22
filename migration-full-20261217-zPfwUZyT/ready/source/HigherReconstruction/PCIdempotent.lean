import HigherReconstruction.PCPairingCone
import HigherReconstruction.PeifferAdjoin

/-!
# The actual two idempotent ideals and the multiplication cones

For a central k → R → Λ, use the R-submodules Λe, eΛ and their
intersection inside Λ. Finite generation comes from Noetherianity,
NOT from any flatness claim on Λ. The corner assumption is required
for interpreting these complexes as the h-words, not for the cone
argument itself.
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

section Ideals
omit [Algebra k R] [IsScalarTower k R Λ]

def left : Submodule R Λ where
  carrier := {x | x * X.e = x}
  zero_mem' := zero_mul _
  add_mem' := by
    intro x y hx hy
    exact (add_mul x y X.e).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro r x hx
    exact (smul_mul_assoc r x X.e).trans (congrArg (r • ·) hx)

def right : Submodule R Λ where
  carrier := {x | X.e * x = x}
  zero_mem' := mul_zero _
  add_mem' := by
    intro x y hx hy
    exact (mul_add X.e x y).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro r x hx
    change X.e * (r • x) = r • x
    rw [mul_smul_comm]
    exact congrArg (r • ·) hx

abbrev N := ↥(left R X)
abbrev M := ↥(right R X)
def corner := left R X ⊓ right R X
abbrev C := ↥(corner R X)

def eL : N R X := ⟨X.e,X.words.he⟩
def eR : M R X := ⟨X.e,X.words.he⟩
def eC : C R X := ⟨X.e,X.words.he,X.words.he⟩

theorem fixesL (x : N R X) : x.val * X.e = x.val := x.property
theorem fixesR (y : M R X) : X.e * y.val = y.val := y.property

def pairing : N R X →ₗ[R] M R X →ₗ[R] Λ :=
  (LinearMap.mul R Λ).compl₁₂ (left R X).subtype (right R X).subtype

theorem pair_mul (x : N R X) (y : M R X) : pairing R X x y = x.val * y.val := rfl

def scalar : R →ₗ[R] C R X := LinearMap.toSpanSingleton R _ (eC R X)

theorem scalar_val (r : R) : (scalar R X r).val = r • X.e := rfl

theorem scalar_mul (a b : R) :
    (scalar R X (a*b)).val = (scalar R X a).val * (scalar R X b).val := by
  rw [scalar_val,scalar_val,scalar_val,smul_mul_assoc,mul_smul_comm,
    show X.e * X.e = X.e from X.words.he,mul_smul]

theorem right_scalar (x : N R X) (a : R) : x.val * (scalar R X a).val = a • x.val := by
  rw [scalar_val,mul_smul_comm,fixesL]

theorem left_scalar (a : R) (y : M R X) : (scalar R X a).val * y.val = a • y.val := by
  rw [scalar_val,smul_mul_assoc,fixesR]

def coefficient (hc : Function.Bijective (scalar R X)) : C R X ≃ₗ[R] R :=
  (LinearEquiv.ofBijective (scalar R X) hc).symm

theorem coefficient_scalar (hc : Function.Bijective (scalar R X)) (a : R) :
    coefficient R X hc (scalar R X a) = a :=
  (LinearEquiv.ofBijective (scalar R X) hc).symm_apply_apply a

theorem scalar_coefficient (hc : Function.Bijective (scalar R X)) (x : C R X) :
    scalar R X (coefficient R X hc x) = x :=
  (LinearEquiv.ofBijective (scalar R X) hc).apply_symm_apply x

end Ideals

def generator : Two k R (N R X) (M R X) 0 := eL R X ⊗ₜ[k] eR R X

theorem generator_d : Pairing.linear k (pairing R X) (generator R X) = X.e :=
  X.words.he

variable (I : Ideal R)

section Complete
variable [IsAdicComplete I Λ]

def map := Pairing.comparison k I (pairing R X)

theorem generator_completed_d :
    Pairing.extended k I (pairing R X) ((map R X I).f 1 (generator R X)) = X.e :=
  (Pairing.commutes k I (pairing R X) (generator R X)).trans (generator_d R X)

theorem identity_zero (x : Λ) : (map R X I).f 0 x = x := rfl

theorem completes (q : ℕ) (x : Two k R (N R X) (M R X) q) :
    (map R X I).f (q+1) x = barCompletion k R (N R X) (M R X) I q x := rfl

end Complete

variable [IsNoetherianRing R] [Module.Finite R Λ]

theorem cone_comparison [IsAdicComplete I R] [FiniteDimensional k (R ⧸ I)]
    (hI : I ≤ Ideal.jacobson ⊥) (q : ℕ) :
    letI := finite_complete I Λ hI
    Function.Bijective (cohomMap (map R X I) q) :=
  Pairing.finite_comparison_iso k I (pairing R X) hI q

theorem local_cone [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)] (q : ℕ) :
    letI := finite_complete (IsLocalRing.maximalIdeal R) Λ (IsLocalRing.maximalIdeal_le_jacobson _)
    Function.Bijective (cohomMap (map R X (IsLocalRing.maximalIdeal R)) q) :=
  cone_comparison R X _ (IsLocalRing.maximalIdeal_le_jacobson _) q

#print axioms scalar_mul
#print axioms right_scalar
#print axioms left_scalar
#print axioms generator_d
#print axioms generator_completed_d
#print axioms completes
#print axioms local_cone
end HigherReconstruction.PCTensor.Words
