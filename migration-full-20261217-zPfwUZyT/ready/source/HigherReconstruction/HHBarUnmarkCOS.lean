import HigherReconstruction.HHBarCFEnds
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

namespace Graph
/-! Canonaco–Ornaghi–Stellari, arXiv:2404.06610v3, Def. 1.18(ii), Lemma 4.1.
The external theorem below is restricted to one object and minimal source
and target. A homotopy there has nullary part zero, so its arity-one
boundary vanishes for minimal objects. We retain only this consequence.
No equivalence, inverse, period or graph data occurs in the theorem. -/
universe ρ
variable {A B : Type ρ} {g : A → ℤ} {t : B → ℤ}
  {m : List A → Letters k A} {r : List B → Letters k B} {i : A} {j : B}

structure UnitModel (g : A → ℤ) (i : A) (m : List A → Letters k A) : Prop where
  empty : m [] = 0
  minimal : ∀ a, m [a] = 0
  grade : ∀ w, ∀ x ∈ (m w).support, g x = degree g w + 1
  square : (insertionBar g m).comp (insertionBar g m) = 0
  unit : Unfold.Unital g i m

def SplitUnit (k : Type u) [Field k] (g : A → ℤ) (i : A) : Prop :=
  ∃ p : Letters k A →ₗ[k] k, p (Finsupp.single i 1) = 1 ∧
    ∀ a, g a ≠ -1 → p (Finsupp.single a 1) = 0

theorem UnitModel.split (s : UnitModel g i m) : SplitUnit k g i := by
  classical
  refine ⟨Finsupp.lapply i,by simp,?_⟩
  intro a na
  have h : a ≠ i := fun e => na (by rw [e,s.unit.degree])
  exact Finsupp.single_eq_of_ne h.symm

def COS41 (k : Type u) [Field k] : Prop :=
  ∀ {A B : Type ρ} {g : A → ℤ} {t : B → ℤ}
    {m : List A → Letters k A} {r : List B → Letters k B} {i : A} {j : B},
    UnitModel g i m → UnitModel t j r → SplitUnit k g i →
    ∀ (f : List A → Letters k B), f [] = 0 → Graded g t f →
    (expand f).comp (insertionBar g m) = (insertionBar t r).comp (expand f) →
    f [i] = Finsupp.single j 1 →
    ∃ F : List A → Letters k B, F [] = 0 ∧ Graded g t F ∧
      (expand F).comp (insertionBar g m) = (insertionBar t r).comp (expand F) ∧
      HigherReconstruction.HHBarMap.Strict i j F ∧ ∀ a, F [a] = f [a]

theorem strictify (cos : COS41.{u,ρ} k) (s : UnitModel g i m) (s' : UnitModel t j r)
    (q : Route g t m r) (hu : q.terms [i] = Finsupp.single j 1) :
    ∃ p : StrictRoute i j g t m r, ∀ a, p.arrow.terms [a] = q.terms [a] := by
  obtain ⟨F,F0,Fg,Fc,Fs,H⟩ :=
    cos s s' s.split q.terms q.no_constant q.graded q.array_chain hu
  have eq : unary F = unary q.terms := by
    unfold unary
    exact congrArg (Finsupp.linearCombination k) (funext H)
  have bij : Function.Bijective (unary F) := eq.symm ▸ q.bijective
  let p : Route g t m r := Route.ofArray F Fg bij Fc
  have val : p.terms = F := by
    funext w
    change corestrict (expand F (word w)) = F w
    rw [← LinearMap.comp_apply,corestrict_expand,taylor_word]
    cases w <;> simp [F0]
  refine ⟨⟨p,by rw [val]; exact Fs⟩,?_⟩
  exact fun a => (congrFun val [a]).trans (H a)

end Graph
#print axioms Graph.UnitModel.split
#print axioms Graph.strictify
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
