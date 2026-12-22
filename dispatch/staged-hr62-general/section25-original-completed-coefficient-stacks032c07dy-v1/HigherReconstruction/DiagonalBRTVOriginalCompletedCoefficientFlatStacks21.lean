import HigherReconstruction.DiagonalBRTVOriginalCompletedCoefficientRegularPrefix21
import Mathlib.RingTheory.Flat.Basic

/-! Named external input for the exact original completed coefficient map.

Stacks Remark 10.160.9 (032C) gives that the finite-variable formal power
series ring of a field is regular local of dimension the variable count.
By Definition 10.60.10 (00KU), a list of that length generating the maximal
ideal is a regular system of parameters. The target hypothesis below is
exactly forward nonzero-divisor at each prefix plus a proper terminal
ideal, i.e. Definition 10.68.1 (00LF). Lemma 10.128.2 (07DY) then gives
flatness. This is one explicit named theorem input on the two power series
rings, not a Lean axiom or a general axiom about completions. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian FormalCoordinateErasure Characteristic.K.HExt.Polar
open FiniteQuotient.Recognition.Periodic
universe u v w
variable (k : Type u) (K : Type v) (I : Type w) [Field k] [Field K] [Algebra k K] [Fintype I]

def OriginalCompletedCoefficientFlatStacks032C07DY21 : Prop :=
  let g := originalCompletedCoefficientMap21 k K I
  letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
  ∀ l : List I,
    IsNoetherianRing (P k I) → IsNoetherianRing (P K I) →
    IsLocalHom g → l.length = Fintype.card I →
    Depth.ideal (l.map (MvPowerSeries.X : I → P k I)) = IsLocalRing.maximalIdeal (P k I) →
    Depth.ideal ((l.map (MvPowerSeries.X : I → P k I)).map g) ≠ ⊤ →
    (∀ (s t : List I) (i : I), l = s ++ (i :: t) →
      let J := Ideal.map g (Depth.ideal (s.map (MvPowerSeries.X : I → P k I)))
      Function.Injective (fun x : P K I ⧸ J => Ideal.Quotient.mk J (g (MvPowerSeries.X i)) * x)) →
    Module.Flat (P k I) (P K I)

theorem originalCompletedCoefficient_flat_of_Stacks032C07DY21
    (input : OriginalCompletedCoefficientFlatStacks032C07DY21 k K I) :
    letI : Algebra (P k I) (P K I) := originalCompletedCoefficientAlgebra21 k K I
    Module.Flat (P k I) (P K I) := by
  classical
  let l := (Finset.univ : Finset I).toList
  have h := originalCompletedCoefficient_orderedParameters21 k K I
  rcases h with ⟨hn,hlen,hmap,hA,hB⟩
  unfold OriginalCompletedCoefficientFlatStacks032C07DY21 at input
  refine input l (BRTV.parameters k I).noetherian (BRTV.parameters K I).noetherian
    (originalCompletedCoefficientMap_local21 k K I) hlen hA ?_ ?_
  · rw [hmap,hB]
    exact (IsLocalRing.maximalIdeal.isMaximal (P K I)).ne_top
  · intro s t i e
    have hn' : (s ++ (i :: t)).Nodup := by
      rw [← e]
      exact hn
    exact originalCompletedCoefficient_regularPrefix21 k K I s t i hn'

#print axioms OriginalCompletedCoefficientFlatStacks032C07DY21
#print axioms originalCompletedCoefficient_flat_of_Stacks032C07DY21
end HigherReconstruction.PointRecovery.Morita.Z2
end
