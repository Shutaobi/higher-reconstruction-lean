import HigherReconstruction.PeifferCountLevel
import HigherReconstruction.PeifferCountChain
/-! # Concrete ordinary/odd Koszul arrows from transported Taylor data -/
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
variable {J : ℤ → Type} [∀ n, Fintype (J n)]
    {μ : Ops k (Sigma J)} {G : Rows k I (Sigma J)}
    (t : Taylor b e (susp J) μ G) (hm : Minimal (susp J) μ)

def toArrow (q : ∀ n, Function.Bijective (t.onClasses hm n)) :
    KoszulModel.Arrow b e (susp J) μ :=
  ⟨terms t, terms_empty t, terms_grade t, intertwine t hm, level t hm q⟩

theorem arrow (a : HasMap e b μ hm) : Nonempty (KoszulModel.Arrow b e (susp J) μ) := by
  obtain ⟨F,hf,q⟩ := a
  exact ⟨toArrow hf hm q⟩

#print axioms toArrow
#print axioms arrow

end HigherReconstruction.ContactDescent.Small.Bridge

