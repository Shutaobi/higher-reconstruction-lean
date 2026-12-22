import HigherReconstruction.GJEquiv
import HigherReconstruction.GJFunctor

/-!
# The complete H⁰ identification for the one-vertex ordinary dg zigzag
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

open Ordinary
def along [Fintype J] {W : Series k J} (G : Gamma (bouquet J) W)
    {S : DG k} (z : DG.Zigzag S G.dg) :
    (Coh.algebra S).carrier.T ≃ₐ[k] (jacobi W).carrier.T :=
  (Coh.along z).trans (h0 G)

theorem along_on_cohomology [Fintype J] {W : Series k J} (G : Gamma (bouquet J) W)
    {S : DG k} (z : DG.Zigzag S G.dg) (x : Coh.H S) :
    along G z x = h0 G (z.equiv 0 x) :=
  congrArg (h0 G) (Coh.along_to_linear z x)

open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg (survives)
variable {I J' : Type u} (q : GradedQuiver I J) (e : I)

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


/-- The actual degree-zero algebra of the ordinary h-adjunction.
In particular H⁰Γ = Jac is proved here, not supplied as an input. -/
def quotientJac [Fintype J'] (i : I) (h : i ≠ e) (hs : ∀ j : I, j ≠ e → j=i)
    (f : J' ≃ {a : J // survives q e a}) :
    (Coh.algebra (Source.dg X)).carrier.T ≃ₐ[k]
    (jacobi ((single_vertex q e i h hs f).potential P.normal)).carrier.T :=
  along ((single_vertex q e i h hs f).image P.normal P.target)
    (bouquetBridge R X hc p P i h hs f)

#print axioms along
#print axioms along_on_cohomology
#print axioms quotientJac
end HigherReconstruction.PCDual.GZ.Jacobi
