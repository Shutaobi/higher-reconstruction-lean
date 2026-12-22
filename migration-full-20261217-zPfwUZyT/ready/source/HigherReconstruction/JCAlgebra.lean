import HigherReconstruction.JCMul
import HigherReconstruction.JCDegree
import HigherReconstruction.JTInput

/-!
# The initial Λ-chart is constructed, not included in the hypotheses

The pseudocompact dg algebra here is the actual weak dual of continuous
tests on Λ, concentrated in degree zero. Its multiplication is the
canonical predual of Λ-multiplication, not a choice of a new law.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open HigherReconstruction.PCTensor.Words
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  {X : HigherReconstruction.HAdjoin.Data k Λ} {I : Ideal R} {S : Ordinary.PC k}

open HigherReconstruction.CompletedBarFiniteAdic
open HigherReconstruction.CompletedBarFiniteRingJets
open HigherReconstruction.CompletedBarFiniteModuleJets
namespace Canonical
variable (k R Λ) (I : Ideal R)
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000


section General
variable {k R Λ I} (X : HigherReconstruction.HAdjoin.Data k Λ)
    {V : Type u} [AddCommGroup V] [Module k V]
    (e : Λ ≃ₗ[k] Dual k V) (h : Tests (moduleMk k R Λ I) e.toLinearMap)

theorem mul_formula (a b : Λ) :
    (comul (coproduct h)).f (PCDual.pairing (e a) (e b)) = e (a*b) := product h a b

def algebra : AlgebraData (degreeZero k V) where
  μ := comul (coproduct h)
  continuous := transpose_continuous _
  assoc := by
    intro x y z
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    obtain ⟨c,rfl⟩ := e.surjective z
    rw [mul_formula,mul_formula,mul_formula,mul_formula,mul_assoc]
  e := e X.e
  grade := single k V _
  closed := (single k V).d_zero _
  idem := by
    rw [mul_formula,show X.e * X.e = X.e from X.words.he]

theorem algebra_mul (a b : Λ) :
    (algebra X e h).pointed.mul (e a) (e b) = e (a*b) := by
  rw [(algebra X e h).mul_eq]
  exact mul_formula e h a b

def unit : (algebra X e h).pointed.UnitAt where
  one := e 1
  grade := single k V _
  left := by
    intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [algebra_mul,one_mul]
  right := by
    intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [algebra_mul,mul_one]

def assemble : Ordinary.PC k :=
  ⟨Cell.of (degreeZero k V),algebra X e h,unit X e h⟩

def coordinates (hc : @Continuous _ _ (adicBasis I Λ).topology (weak k V) e)
    (hr : @Continuous _ _ (weak k V) (adicBasis I Λ).topology e.symm) :
    Coeff I X (assemble X e h) where
  E := e
  cont := hc
  inv := hr
  grade := fun _ => single k V _
  one := rfl
  vertex := rfl
  mul a b := (algebra_mul X e h a b).symm
end General

variable {k R Λ} (X : HigherReconstruction.HAdjoin.Data k Λ)
  [IsNoetherianRing R] [Module.Finite R Λ] [FiniteDimensional k (R ⧸ I)]
  [IsAdicComplete I Λ]

def pc : Ordinary.PC k :=
  assemble X (chart k R Λ I)
    (adic_tests _ (continuous k R Λ I) (inverse k R Λ I))

def witness : Coeff I X (pc I X) :=
  coordinates X (chart k R Λ I)
    (adic_tests _ (continuous k R Λ I) (inverse k R Λ I))
    (continuous k R Λ I) (inverse k R Λ I)

theorem value (a : Λ) (v : Test k R Λ I) :
    (witness I X).E a v = v.val a := chart_apply k R Λ I a v

#print axioms algebra
#print axioms pc
#print axioms witness
#print axioms value
end Canonical
end HigherReconstruction.PCDual.Joint
