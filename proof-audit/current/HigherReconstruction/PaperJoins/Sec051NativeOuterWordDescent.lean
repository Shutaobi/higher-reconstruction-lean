import HigherReconstruction.PaperJoins.Sec051PeifferColumnRow
import HigherReconstruction.PaperJoins.Sec051OriginalSyzygyQuotient

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
open FiniteQuotient FiniteQuotient.Standard
open HigherReconstruction.IdempotentWords.OriginalColumnRowPC
open OriginalColumnRowPC
open HigherReconstruction.OriginalSyzygyQuotientPC
open scoped TensorProduct
universe u

section WordOperations
variable {K L : Type u} [Field K] [Ring L] [Algebra K L] (V : IdempotentWords K L)

/-- Not another action: exactly the original two quotient linear maps, elaborated at their owner. -/
def wordLeft (a : L) : V.D →ₗ[K] V.D := V.fragment.lbar a
def wordRight (a : L) : V.D →ₗ[K] V.D := V.fragment.rbar a

theorem wordLeft_pure (a : L) (x : V.L) (y : V.R) :
    wordLeft V a (V.π (x ⊗ₜ[K] y)) = V.π (V.shiftL a x ⊗ₜ[K] y) :=
  (V.fragment.lbar_π a (x ⊗ₜ[K] y)).trans (congrArg V.π (V.l_pure a x y))

theorem wordRight_pure (a : L) (x : V.L) (y : V.R) :
    wordRight V a (V.π (x ⊗ₜ[K] y)) = V.π (x ⊗ₜ[K] V.shiftR a y) :=
  (V.fragment.rbar_π a (x ⊗ₜ[K] y)).trans (congrArg V.π (V.r_pure a x y))
end WordOperations

variable (K R M : Type u) [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]

private theorem columnPush (a : Module.End R M) (x : (wordsPC K R M).L) :
    columnR R M ((wordsPC K R M).shiftL (Standard.push a) x).val =
      a (columnR R M x.val) := rfl

private theorem rowPush (b : Module.End R M) (y : (wordsPC K R M).R) :
    rowR R M ((wordsPC K R M).shiftR (Standard.push b) y).val =
      (pre R M b) (rowR R M y.val) := LinearMap.ext (fun _ => rfl)

theorem originalOuter_pure (a b : Module.End R M)
    (x : (wordsPC K R M).L) (y : (wordsPC K R M).R) :
    originalColumnRow K R M (wordLeft (wordsPC K R M) (Standard.push a)
      (wordRight (wordsPC K R M) (Standard.push b) ((wordsPC K R M).π (x ⊗ₜ[K] y)))) =
      TensorProduct.map a (pre R M b) (columnR R M x.val ⊗ₜ[R] rowR R M y.val) := by
  rw [wordRight_pure, wordLeft_pure, originalColumnRow_pure, columnPush, rowPush,
    TensorProduct.map_tmul]

/-- The actual R ⊕ M words are the only object in this descent. There is no
surjectivity call on bare U, no new instance, and no new balancing hypothesis. -/
theorem originalColumnRow_outer (a b : Module.End R M) (z : (wordsPC K R M).D) :
    originalColumnRow K R M (wordLeft (wordsPC K R M) (Standard.push a)
      (wordRight (wordsPC K R M) (Standard.push b) z)) =
        TensorProduct.map a (pre R M b) (originalColumnRow K R M z) := by
  let F : (wordsPC K R M).D →ₗ[K] M ⊗[R] (M →ₗ[R] R) :=
    (originalColumnRow K R M).comp
      ((wordLeft (wordsPC K R M) (Standard.push a)).comp (wordRight (wordsPC K R M) (Standard.push b)))
  let v := (TensorProduct.map a (pre R M b)).restrictScalars K
  let G : (wordsPC K R M).D →ₗ[K] M ⊗[R] (M →ₗ[R] R) := v.comp (originalColumnRow K R M)
  let f : (wordsPC K R M).L →ₗ[K] (wordsPC K R M).R →ₗ[K] M ⊗[R] (M →ₗ[R] R) :=
    ((LinearMap.restrictScalars₁₂ K K
      ((TensorProduct.mk R M (M →ₗ[R] R)).compl₁₂ (columnR R M) (rowR R M))).domRestrict₁₂
        (wordsPC K R M).L (wordsPC K R M).R).compr₂ v
  have hF (x : (wordsPC K R M).L) (y : (wordsPC K R M).R) :
      F ((wordsPC K R M).π (x ⊗ₜ[K] y)) = f x y :=
    originalOuter_pure K R M a b x y
  have hG (x : (wordsPC K R M).L) (y : (wordsPC K R M).R) :
      G ((wordsPC K R M).π (x ⊗ₜ[K] y)) = f x y :=
    congrArg v (originalColumnRow_pure K R M x y)
  have hmid (x : (wordsPC K R M).L) (c : (wordsPC K R M).C) (y : (wordsPC K R M).R) :
      f ((wordsPC K R M).LC x c) y = f x ((wordsPC K R M).CR c y) :=
    (hG _ _).symm.trans ((congrArg G ((wordsPC K R M).balance x c y)).trans (hG _ _))
  obtain ⟨_, _, unique⟩ := ((wordsPC K R M).balanced_tensor f).mpr hmid
  exact LinearMap.congr_fun ((unique F hF).trans (unique G hG).symm) z

#print axioms originalOuter_pure
#print axioms originalColumnRow_outer
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC
end
