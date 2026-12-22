import HigherReconstruction.HR42BoothCeActualFixedTerms

/-! Booth's supported generator on the actual ordinary bar prefixes.
Its image is left multiplication by the literal h, including every
term above the initial column. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar PCTensor.Faces
open HigherReconstruction.CompletedBarUnitInsertion
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) (hc : Function.Bijective (scalar R X))

def boothCeColumnToCorner : N R X →ₗ[R] C R X :=
  (((LinearMap.mul R Λ) X.e).comp (left R X).subtype).codRestrict
    (corner R X) (fun y => by
      change (X.e * y.val) * X.e = X.e * y.val ∧ X.e * (X.e * y.val) = X.e * y.val
      constructor
      · rw [mul_assoc, fixesL R X y]
      · rw [← mul_assoc, X.words.he])

def boothCeColumnScalarRead : N R X →ₗ[k] R :=
  (((coefficient R X hc).toLinearMap).comp (boothCeColumnToCorner R X)).restrictScalars k

theorem boothCeColumnScalarRead_val (y : N R X) :
    (scalar R X (boothCeColumnScalarRead R X hc y)).val = X.e * y.val :=
  congrArg Subtype.val (scalar_coefficient R X hc (boothCeColumnToCorner R X y))

def boothCePrepend : ∀ n, Term k R (N R X) n →ₗ[k] Term k R (N R X) (n+1)
  | 0 => (TensorProduct.mk k (N R X) R (eL R X)).comp (boothCeColumnScalarRead R X hc)
  | n+1 => TensorProduct.map (boothCePrepend n) (LinearMap.id : R →ₗ[k] R)

theorem boothCePrepend_succ (n : ℕ) (x : Term k R (N R X) n) (a : R) :
    boothCePrepend R X hc (n+1) (x ⊗ₜ[k] a) = (boothCePrepend R X hc n x) ⊗ₜ[k] a := by
  exact TensorProduct.map_tmul (boothCePrepend R X hc n) (LinearMap.id : R →ₗ[k] R) x a

theorem boothCePrepend_read (n : ℕ) (x : Term k R (N R X) n) :
    enc R X (n+1) (boothCePrepend R X hc n x) = X.hc * enc R X n x := by
  induction n with
  | zero =>
    change N R X at x
    change enc R X (0+1) (eL R X ⊗ₜ[k] boothCeColumnScalarRead R X hc x) =
      X.hc * enc R X 0 x
    rw [enc_succ, enc_zero, enc_zero, boothCeColumnScalarRead_val]
    change X.i X.e * X.hc * X.i (X.e * x.val) = X.hc * X.i x.val
    rw [X.eh, map_mul, ← mul_assoc, X.he]
  | succ n ih =>
    change Term k R (N R X) n ⊗[k] R at x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | tmul t a =>
      rw [boothCePrepend_succ, enc_succ, enc_succ, ih]
      simp only [mul_assoc]

theorem boothCeH_generator :
    enc R X 1 (eL R X ⊗ₜ[k] (1 : R)) = X.hc := by
  rw [enc_succ, enc_zero, scalar_val, one_smul]
  change X.i X.e * X.hc * X.i X.e = X.hc
  rw [X.eh, X.he]

theorem boothCePrepend_BoundaryFixed (n : ℕ) (x : Term k R (N R X) n) :
    (boothCePositiveTermEquiv R X hc n (boothCePrepend R X hc n x)).val =
      X.hc * enc R X n x :=
  (boothCePositiveTermEquiv_val R X hc n _).trans (boothCePrepend_read R X hc n x)

#print axioms boothCeH_generator
#print axioms boothCePrepend_read
#print axioms boothCePrepend_BoundaryFixed
end HigherReconstruction.PCTensor.Words
end
