import HigherReconstruction.PeifferCountUniqueness
import HigherReconstruction.HHBarKoszulSquare
/-! # One generic named uniqueness theorem, with the target identities checked -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked
open HHBarMap BarNormalizedDefect
open scoped Classical
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w}
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
open FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalScalar
open DiagonalTower DiagonalClasses DiagonalEnriched
open Characteristic.K Characteristic.K.Axis.Residual
open Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.Unfold
variable {I : Type w} [Fintype I] [DecidableEq I] {b : I → P k I} {e : Bool}
  {m : Ops k A} {g₀ : A → ℤ} {F : Rows k I A}
set_option synthInstance.maxHeartbeats 200000

/-- Only positive arities encode the uncurved algebra; zero value at
the empty list here is the convention used on the dg target. -/
structure Target (h : A → ℤ) (s : Ops k A) : Prop where
  empty : s [] = 0
  grade : ∀ w i, i ∈ (s w).support → h i = degree h w + 1
  square : (insertionBar h s).comp (insertionBar h s) = 0

structure ToTarget (g : A → ℤ) (r : Ops k A) (h : B → ℤ) (s : Ops k B) where
  f : List A → Letters k B
  empty : f [] = 0
  grade : Graded g h f
  chain : (expand f).comp (insertionBar g r) = (insertionBar h s).comp (expand f)
  qi : ∀ n, LevelQuasi g h f s n

/-- Keller §§3.3, 3.4, 3.7(b), independently of all Koszul coordinates or charts. -/
def Uniqueness (k : Type u) [Field k] : Prop :=
  ∀ {L : Type} {R C : Type z} {g : L → ℤ} {h : R → ℤ} {j : C → ℤ}
    {r : Ops k L} {s : Ops k R} {t : Ops k C},
    Plain g r → Plain h s → Target j t → ToTarget g r j t → ToTarget h s j t →
    ∃ f : List L → Letters k R, Graded g h f ∧ Function.Bijective (unary f) ∧
      (expand f).comp (insertionBar g r) = (insertionBar h s).comp (expand f)

theorem target_valid (b : I → P k I) (e : Bool) :
    Target (graded k I e) (operations b e) :=
  ⟨(present b e).zero,fun w i hi => ((raw_grade b).support e w i hi).1,
    target_square b e⟩

def asTarget (a : KoszulModel.Arrow b e g₀ m) :
    ToTarget g₀ m (graded k I e) (operations b e) :=
  ⟨a.f, a.empty, a.grade, a.chain, a.qi⟩

theorem Uniqueness.at_target (q : Uniqueness.{u,max u w} k) (b : I → P k I) (e : Bool) :
    Comparison.{u,w,max u w} b e := by
  intro L R g h r s hr hs u v
  exact q hr hs (target_valid b e) (asTarget u) (asTarget v)

#print axioms target_valid
#print axioms Uniqueness.at_target

end HigherReconstruction.ContactDescent.Small.Bridge

