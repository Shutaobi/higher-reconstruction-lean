import HigherReconstruction.PaperJoins.Sec033ActualDegreeLabelPeriodReindex
import HigherReconstruction.PeifferCountCoordinates
import HigherReconstruction.HHBarKoszulMinimal
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! Finiteness of the ORIGINAL choice of exterior palette. No new
finite-label hypothesis: the actual local minimal comparison identifies
each integer-degree fibre with the original corrected contraction
cohomology coordinates. Two fibres contain all parity labels. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular Characteristic.Unfold
open scoped Classical
variable {k I S : Type} [Field k] [Fintype I] [DecidableEq I]
    {a : I→P k I} {d : Bool} {g : S→ℤ} {m : Ops k (S×ℤ)}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

theorem actualModelDegreeLabelFinite33
    (M : KoszulModel.Minimal a d (wt d g) m)
    (clean : ∀ i,constantCoeff (a i)=0) (n : ℤ) :
    Finite (ActualDegreeLabel33 d g n) := by
  let e : (ActualDegreeLabel33 d g n→₀ k) ≃ₗ[k] (Coord I d n→k) :=
    (Finsupp.supportedEquivFinsupp (R:=k) {i : S×ℤ | wt d g i=n-1}).symm.trans
      ((M.arrow.onH n).trans (coords clean d n))
  let basis : Module.Basis (ActualDegreeLabel33 d g n) k (Coord I d n→k) :=
    (Finsupp.basisSingleOne : Module.Basis (ActualDegreeLabel33 d g n) k
      (ActualDegreeLabel33 d g n→₀ k)).map e
  exact Module.Finite.finite_basis basis

theorem actualModelBaseLabelsFinite33
    (M : KoszulModel.Minimal a d (wt d g) m)
    (clean : ∀ i,constantCoeff (a i)=0) : Finite S := by
  cases d
  · letI : Finite (ActualDegreeLabel33 false g 0) := actualModelDegreeLabelFinite33 M clean 0
    letI : Finite (ActualDegreeLabel33 false g 1) := actualModelDegreeLabelFinite33 M clean 1
    let f : S→(ActualDegreeLabel33 false g 0 ⊕ ActualDegreeLabel33 false g 1) :=
      fun i => if e : (g i+1)%2=0 then
        Sum.inl ⟨(i,-((g i+1)/2)),by
          change g i+2*(-((g i+1)/2))=0-1
          omega⟩
      else
        Sum.inr ⟨(i,-((g i+1)/2)),by
          change g i+2*(-((g i+1)/2))=1-1
          omega⟩
    have hi : Function.LeftInverse
        (Sum.elim (fun i : ActualDegreeLabel33 false g 0=>i.val.1)
          (fun i : ActualDegreeLabel33 false g 1=>i.val.1)) f := by
      intro i
      dsimp only [f]
      split <;> rfl
    exact Finite.of_injective f hi.injective
  · letI : Finite (ActualDegreeLabel33 true g 0) := actualModelDegreeLabelFinite33 M clean 0
    let f : S→ActualDegreeLabel33 true g 0 := fun i=> ⟨(i,-1-g i),by
      change g i+1*(-1-g i)=0-1
      omega⟩
    have hi : Function.LeftInverse (fun x : ActualDegreeLabel33 true g 0=>x.val.1) f :=
      fun _=>rfl
    exact Finite.of_injective f hi.injective

#print axioms actualModelDegreeLabelFinite33
#print axioms actualModelBaseLabelsFinite33
end HigherReconstruction.ContactDescent.Small.Bridge
