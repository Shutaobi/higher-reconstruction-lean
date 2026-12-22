import HigherReconstruction.HR42BoothCeActualBarChain
import HigherReconstruction.HR42BoothCePrependContraction

/-! The sign converting the augmented bar differential to the
standard mapping-cone convention. Degree zero is unchanged and
the Bar^{-n} part is multiplied by (-1)^n. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar PCTensor.Faces
universe u
variable (k : Type u) [Field k]

def boothCeConeSign : ℕ → k
  | 0 => 1
  | n+1 => (-1 : k)^n

theorem boothCeConeSign_sq (n : ℕ) : boothCeConeSign k n * boothCeConeSign k n = 1 := by
  cases n with
  | zero => exact one_mul (1:k)
  | succ n =>
    change (-1 : k)^n * (-1 : k)^n = 1
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

variable {k} (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ) (hc : Function.Bijective (scalar R X))

def boothCeConeD : ∀ n, Term k R (N R X) (n+1) →ₗ[k] Term k R (N R X) n
  | 0 => D k R (N R X) 0
  | n+1 => -(D k R (N R X) (n+1))

def boothCeConeScale (n : ℕ) : Term k R (N R X) n ≃ₗ[k] Term k R (N R X) n := by
  let ls := LinearMap.lsmul k (Term k R (N R X) n) (boothCeConeSign k n)
  have idM : ls.comp ls = LinearMap.id := by
    apply LinearMap.ext
    intro t
    change boothCeConeSign k n • (boothCeConeSign k n • t) = t
    rw [smul_smul, boothCeConeSign_sq, one_smul]
  exact LinearEquiv.ofLinear ls ls idM idM

def boothCeStandardConeEquiv (n : ℕ) :
    Term k R (N R X) n ≃ₗ[k] boothCeFixedTerm X n :=
  (boothCeConeScale R X n).trans (boothCeAllTermEquiv R X hc n)

theorem boothCeStandardConeEquiv_val (n : ℕ) (t : Term k R (N R X) n) :
    (boothCeStandardConeEquiv R X hc n t).val = boothCeConeSign k n • enc R X n t := by
  change (boothCeAllTermEquiv R X hc n (boothCeConeSign k n • t)).val = _
  rw [boothCeAllTermEquiv_val, map_smul]

theorem boothCeStandardConeEquiv_d (n : ℕ) (t : Term k R (N R X) (n+1)) :
    boothCeRawDown X n (boothCeStandardConeEquiv R X hc (n+1) t) =
      boothCeStandardConeEquiv R X hc n (boothCeConeD R X n t) := by
  apply Subtype.ext
  change X.d (boothCeStandardConeEquiv R X hc (n+1) t).val =
    (boothCeStandardConeEquiv R X hc n (boothCeConeD R X n t)).val
  rw [boothCeStandardConeEquiv_val, boothCeStandardConeEquiv_val, map_smul, d_enc]
  cases n with
  | zero => simp only [boothCeConeD, boothCeConeSign, pow_zero, one_smul]
  | succ n =>
    change (-1:k)^(n+1) • enc R X (n+1) (D k R (N R X) (n+1) t) =
      (-1:k)^n • enc R X (n+1) (-(D k R (N R X) (n+1) t))
    rw [pow_succ, mul_neg_one, map_neg, neg_smul, smul_neg]

def boothCeConePrepend : ∀ n, Term k R (N R X) n →ₗ[k] Term k R (N R X) (n+1)
  | 0 => boothCePrepend R X hc 0
  | n+1 => -(boothCePrepend R X hc (n+1))

theorem boothCeStandardConeEquiv_h (n : ℕ) (t : Term k R (N R X) n) :
    (boothCeStandardConeEquiv R X hc (n+1) (boothCeConePrepend R X hc n t)).val =
      X.hc * (boothCeStandardConeEquiv R X hc n t).val := by
  rw [boothCeStandardConeEquiv_val, boothCeStandardConeEquiv_val]
  cases n with
  | zero => simp only [boothCeConePrepend, boothCeConeSign, pow_zero, one_smul, boothCePrepend_read]
  | succ n =>
    change (-1:k)^(n+1) • enc R X (n+2) (-(boothCePrepend R X hc (n+1) t)) =
      X.hc * ((-1:k)^n • enc R X (n+1) t)
    rw [map_neg, smul_neg, boothCePrepend_read, pow_succ, mul_neg_one, neg_smul, neg_neg,
      mul_smul_comm]

#print axioms boothCeStandardConeEquiv_h
#print axioms boothCeStandardConeEquiv_d
end HigherReconstruction.PCTensor.Words
end
