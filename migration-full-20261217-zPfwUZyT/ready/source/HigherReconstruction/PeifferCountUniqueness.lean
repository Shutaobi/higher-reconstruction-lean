import HigherReconstruction.PeifferCountArrow
import HigherReconstruction.HHBarRouteArrow
/-!
# The exact single-target minimal-model uniqueness input

The two uses of Keller §§3.3, 3.4, 3.7 are *local*.  Each compares two
minimal sources mapping to the same Koszul algebra. No mixed-target
comparison, marked period or Clifford generator is assumed. Arrays encode
the positive arities only: insertionBar does not insert an empty word.
-/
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


structure Plain (g : A → ℤ) (r : Ops k A) : Prop where
  zero : ∀ i, r [i] = 0
  grade : ∀ w i, i ∈ (r w).support → g i = degree g w + 1
  square : (insertionBar g r).comp (insertionBar g r) = 0

theorem plain (h : Minimal g₀ m) : Plain g₀ m :=
  ⟨h.unary,h.grade,h.full⟩

/-- External uniqueness, in the weaker Taylor-array rather than bar-iso form.
Only the left-hand source has to use small labels, as it is the descended one. -/
def Comparison (b : I → P k I) (e : Bool) : Prop :=
  ∀ {L : Type} {R : Type z} {g : L → ℤ} {h : R → ℤ} {r : Ops k L} {s : Ops k R},
    Plain g r → Plain h s → KoszulModel.Arrow b e g r →
    KoszulModel.Arrow b e h s → ∃ f : List L → Letters k R,
      Graded g h f ∧ Function.Bijective (unary f) ∧
      (expand f).comp (insertionBar g r) = (insertionBar h s).comp (expand f)

variable {J : ℤ → Type} [∀ n, Fintype (J n)] {μ : Ops k (Sigma J)}
    {R : Type z} {h : R → ℤ} {r : Ops k R}

theorem route (a : Comparison.{u,w,z} b e)
    (hm : Minimal (susp J) μ) (hr : Plain h r)
    (x : HasMap e b μ hm) (y : KoszulModel.Arrow b e h r) :
    Nonempty (Route (susp J) h μ r) := by
  obtain ⟨l⟩ := arrow hm x
  obtain ⟨f,hf,bf,cf⟩ := a (plain hm) hr l y
  exact ⟨Route.ofArray f hf bf cf⟩

#print axioms route

end HigherReconstruction.ContactDescent.Small.Bridge

