import HigherReconstruction.GWFinal

/-!
# One-vertex models attached to local algebraic h-adjunctions
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Extension
open Chain Weights Ordinary
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]
  {W : Series k J} {V : Series k K}

def Model (S : DG k) : Prop :=
  ∃ (J : Type u) (_ : Fintype J) (W : Series k J) (G : Gamma (bouquet J) W),
    Nonempty (DG.Zigzag S G.dg)

open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (survives)
variable {I : Type u} {q : GradedQuiver I J} {e : I}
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
  {T : PC k}
  (hc : Function.Bijective (scalar R X))
  (p : Raw.Zigzag (Raw.forget (Canonical.start R X)) (Raw.forget T))
  (P : Presentation q e T W)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000


variable {B : Type u} [Ring B] [Algebra k B] [IsLocalRing B]
    (φ : (Coh.algebra (Source.dg X)).carrier.T ≃ₐ[k] B)


include hc p P φ in
theorem model_of_local : Model (Source.dg X) := by
  obtain ⟨i,hi,hs⟩ := one_remains R X hc p P φ
  let L := single_vertex q e i hi hs (Equiv.refl _)
  exact ⟨{a : J // survives q e a},inferInstance,L.potential P.normal,L.image P.normal P.target,
    ⟨bouquetBridge R X hc p P i hi hs (Equiv.refl _)⟩⟩

#print axioms model_of_local
end Extension
end HigherReconstruction.PCDual.GZ.Jacobi
