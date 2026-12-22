import HigherReconstruction.GZBridge
import HigherReconstruction.GZClass

/-!
# Proposition geom:ginzburg, conditional precisely on the original marked model
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

open Ordinary Unbounded Joint
open HigherReconstruction.PCTensor
open HigherReconstruction.PCTensor.Words
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts

variable {R Λ : Type u} [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

variable (R) (X : HigherReconstruction.HAdjoin.Data k Λ)
  {q e} [Fintype J] {W : Series k J} {T : PC k}
  (hc : Function.Bijective (scalar R X))
  (p : Raw.Zigzag (Raw.forget (Canonical.start R X)) (Raw.forget T))
  (P : Presentation q e T W)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000


/-- A change of representatives, including the choice of start of
every cyclic word in the projected potential, is harmless. -/
def bridgeClass {U : Series k J} (S : Target q e U)
    (h : ∀ n, eraseCyc (survives q e) k (trace k J (W n)) = trace k J (U n)) :
    DG.Zigzag (Source.dg X) S.dg := by
  have eq : Same (cut q e W) U := fun n => (cut_class q e W n).trans (h n)
  rw [←P.target.invariant S eq]
  exact bridge R X hc p P

include hc in
/-- External input: VdB's original complete *marked* minimal model,
including the comparison as quasi-isomorphisms on underlying complexes.
The separate scalar hypothesis is the identification R ≅ eΛe.
The conclusion concerns the ordinary h-adjoined algebraic model. -/
theorem ordinary_ginzburg
    (given : ∃ T : PC k, Nonempty (Raw.Zigzag (Raw.forget (Canonical.start R X))
        (Raw.forget T)) ∧ Nonempty (Presentation q e T W)) :
    Normal q W ∧ Normal q (cut q e W) ∧
    (∀ n, trace k J (cut q e W n) = eraseCyc (survives q e) k (trace k J (W n))) ∧
    ∃! S : Target q e (cut q e W), Nonempty (DG.Zigzag (Source.dg X) S.dg) := by
  obtain ⟨T',⟨p'⟩,⟨P'⟩⟩ := given
  exact ⟨P'.normal,P'.target.equations.normal,cut_class q e W,
    P'.target,⟨bridge R X hc p' P'⟩,fun S _ => S.unique P'.target⟩

#print axioms bridgeClass
#print axioms ordinary_ginzburg
end HigherReconstruction.PCDual.GZ
