import HigherReconstruction.HR42BoothCePrependContraction
import HigherReconstruction.HR42BoothCePrefixCoordinates

/-! The h-generator on the actual positive terms is right R-linear,
and its coordinate map reads the literal left multiplication by h.
No choice of a different nullhomotopy is involved. -/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin PCTensor.Bar
open HigherReconstruction.CompletedBarUnitInsertion
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    {Λ : Type u} [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    (X : Data k Λ)

theorem boothCePrepend_right (hc : Function.Bijective (scalar R X)) (n : ℕ)
    (x : Term k R (N R X) (n+1)) (a : R) :
    boothCePrepend R X hc (n+1) (rightAct k R (N R X) (n+1) x a) =
      rightAct k R (N R X) (n+1+1) (boothCePrepend R X hc (n+1) x) a := by
  change Term k R (N R X) n ⊗[k] R at x
  induction x using TensorProduct.induction_on with
  | zero => simp only [rightAct_zero_arg,map_zero]
  | tmul x r =>
    rw [rightAct_succ, boothCePrepend_succ, boothCePrepend_succ, rightAct_succ]
  | add x y hx hy =>
    let p := boothCePrepend R X hc (n+1)
    calc
      _ = p (rightAct k R (N R X) (n+1) x a + rightAct k R (N R X) (n+1) y a) :=
        congrArg p (rightAct_add k R (N R X) (n+1) x y a)
      _ = p (rightAct k R (N R X) (n+1) x a) + p (rightAct k R (N R X) (n+1) y a) :=
        p.map_add _ _
      _ = rightAct k R (N R X) (n+1+1) (p x) a + rightAct k R (N R X) (n+1+1) (p y) a :=
        congrArg₂ (· + ·) hx hy
      _ = rightAct k R (N R X) (n+1+1) (p x + p y) a :=
        (rightAct_add k R (N R X) (n+1+1) (p x) (p y) a).symm
      _ = _ :=
        (congrArg (fun z : Term k R (N R X) (n+1+1) => rightAct k R (N R X) (n+1+1) z a)
          (p.map_add x y)).symm

variable {I : ℕ → Type u} [∀ n, DecidableEq (I n)]
    (B : ∀ n, Module.Basis (I n) k (Term k R (N R X) n))

def boothCeCoordinateH (hc : Function.Bijective (scalar R X)) (n : ℕ) :
    (I n →₀ R) →ₗ[R] (I (n+1) →₀ R) where
  toFun x := boothCePrefixCoordinates R X B (n+1)
    (boothCePrepend R X hc (n+1) ((boothCePrefixCoordinates R X B n).symm x))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    change boothCePrefixCoordinates R X B (n+1)
      (boothCePrepend R X hc (n+1) ((boothCePrefixCoordinates R X B n).symm (a • x))) =
      a • boothCePrefixCoordinates R X B (n+1)
        (boothCePrepend R X hc (n+1) ((boothCePrefixCoordinates R X B n).symm x))
    rw [boothCePrefixCoordinates_symm_smul, boothCePrepend_right, boothCePrefixCoordinates_smul]

theorem boothCeCoordinateH_raw (hc : Function.Bijective (scalar R X)) (n : ℕ) (f : I n →₀ R) :
    enc R X (n+1+1) ((boothCePrefixCoordinates R X B (n+1)).symm (boothCeCoordinateH R X B hc n f)) =
      X.hc * enc R X (n+1) ((boothCePrefixCoordinates R X B n).symm f) := by
  change enc R X (n+1+1) ((boothCePrefixCoordinates R X B (n+1)).symm
    (boothCePrefixCoordinates R X B (n+1)
      (boothCePrepend R X hc (n+1) ((boothCePrefixCoordinates R X B n).symm f)))) = _
  rw [LinearEquiv.symm_apply_apply, boothCePrepend_read]

#print axioms boothCePrepend_right
#print axioms boothCeCoordinateH_raw
end HigherReconstruction.PCTensor.Words
end
