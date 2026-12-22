import HigherReconstruction.GRRelabel
import HigherReconstruction.GRSingleton
import HigherReconstruction.GRUnique

/-!
# §6.4 with the target on the literal surviving alphabet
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

variable {I' J' : Type u} (r : GradedQuiver I' J')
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
  {q e r} [Fintype J] {W : Series k J} {T : PC k}
  (hc : Function.Bijective (scalar R X))
  (p : Raw.Zigzag (Raw.forget (Canonical.start R X)) (Raw.forget T))
  (P : Presentation q e T W)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000


/-- Endpoints are now the algebraic h-adjunction and Γ on a genuinely
smaller graph. No map between the two completed path products is given. -/
def relabelBridge [Fintype J'] (L : Relabel q e r) :
    DG.Zigzag (Source.dg X) (L.image P.normal P.target).dg :=
  .fwd (bridge R X hc p P) (L.reindex P.normal P.target)

def deletedBridge :
    DG.Zigzag (Source.dg X) ((actual q e).image P.normal P.target).dg :=
  relabelBridge R X hc p P (actual q e)

def bouquetBridge [Fintype J'] (i : I) (h : i ≠ e) (hs : ∀ j : I, j ≠ e → j=i)
    (f : J' ≃ {a : J // survives q e a}) :
    DG.Zigzag (Source.dg X) ((single_vertex q e i h hs f).image P.normal P.target).dg :=
  relabelBridge R X hc p P (single_vertex q e i h hs f)

include hc in
theorem ginzburg [Fintype J'] (L : Relabel q e r)
    (given : ∃ T : PC k, Nonempty (Raw.Zigzag (Raw.forget (Canonical.start R X))
        (Raw.forget T)) ∧ Nonempty (Presentation q e T W)) :
    ∃ U : Series k J', Normal r U ∧
      (∀ n w, U n w = W n (List.map L.a w)) ∧
      (∀ n, copy k L.a (U n) = cut q e W n) ∧
      ∃! G : Gamma r U, Nonempty (DG.Zigzag (Source.dg X) G.dg) := by
  obtain ⟨T',⟨p'⟩,⟨P'⟩⟩ := given
  exact ⟨L.potential P'.normal,L.normal P'.normal,L.coeff P'.normal,L.push P'.normal,
    L.image P'.normal P'.target,⟨relabelBridge R X hc p' P' L⟩,fun G _ => G.unique _⟩

#print axioms deletedBridge
#print axioms bouquetBridge
#print axioms ginzburg
end HigherReconstruction.PCDual.GZ
