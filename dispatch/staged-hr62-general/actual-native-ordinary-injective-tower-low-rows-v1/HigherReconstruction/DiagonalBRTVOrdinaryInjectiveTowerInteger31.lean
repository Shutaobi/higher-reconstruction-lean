import HigherReconstruction.DiagonalBRTVOrdinaryInjectiveTower31
import HigherReconstruction.DiagonalTowerComplex

/-! The ordinary Peiffer tower in the project's actual integer
cochain, without any finite-generation requirement on the terms. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.ExtTest
open DiagonalTower
universe u
variable (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A]

def actualInjectiveTowerIntTerm31 (Q : Object A) : ℤ → Type u
  | .ofNat n => (actualInjectiveTowerEmbedding31 k Q n).J
  | .negSucc _ => ↥(⊥ : Submodule A A)

local instance actualInjectiveTowerIntAdd31 (Q : Object A) (i : ℤ) :
    AddCommGroup (actualInjectiveTowerIntTerm31 k Q i) := by
  cases i with
  | ofNat n => exact (actualInjectiveTowerEmbedding31 k Q n).add
  | negSucc _ => exact inferInstanceAs (AddCommGroup (↥(⊥ : Submodule A A)))

local instance actualInjectiveTowerIntModule31 (Q : Object A) (i : ℤ) :
    Module A (actualInjectiveTowerIntTerm31 k Q i) := by
  cases i with
  | ofNat n => exact (actualInjectiveTowerEmbedding31 k Q n).mod
  | negSucc _ => exact inferInstanceAs (Module A (↥(⊥ : Submodule A A)))

def actualInjectiveTowerIntD31 (Q : Object A) (i : ℤ) :
    actualInjectiveTowerIntTerm31 k Q i →ₗ[A] actualInjectiveTowerIntTerm31 k Q (i+1) := by
  cases i with
  | ofNat n => exact actualInjectiveTowerD31 k Q n
  | negSucc _ => exact 0

def actualInjectiveTowerCochain31 (Q : Object A) : Cochain.{u,u} A where
  X := actualInjectiveTowerIntTerm31 k Q
  group := actualInjectiveTowerIntAdd31 k Q
  module := actualInjectiveTowerIntModule31 k Q
  d := actualInjectiveTowerIntD31 k Q
  dd i x := by
    cases i with
    | ofNat n => exact actualInjectiveTowerD_sq31 k Q n x
    | negSucc n =>
      change actualInjectiveTowerIntD31 k Q (Int.negSucc n+1) 0 = 0
      exact map_zero _

theorem actualInjectiveTowerCochain_natD31 (Q : Object A) (n : ℕ)
    (x : (actualInjectiveTowerEmbedding31 k Q n).J) :
    (actualInjectiveTowerCochain31 k Q).d (Int.ofNat n) x = actualInjectiveTowerD31 k Q n x := rfl

theorem actualInjectiveTowerCochain_exactAtSucc31 (Q : Object A) (n : ℕ) :
    Function.Exact ((actualInjectiveTowerCochain31 k Q).d (Int.ofNat n))
      ((actualInjectiveTowerCochain31 k Q).d (Int.ofNat n+1)) :=
  actualInjectiveTowerD_exact31 k Q n

#print axioms actualInjectiveTowerCochain31
#print axioms actualInjectiveTowerCochain_natD31
#print axioms actualInjectiveTowerCochain_exactAtSucc31
end HigherReconstruction.FiniteQuotient.ExtTest
