import HigherReconstruction.JTOrdinary
import HigherReconstruction.UBFinal

/-!
# Theorem ordinary-completed-bridge, §6.3

Starting point: a finite algebra Λ over a complete Noetherian local
base with R ≃ eΛe, and a marked topological coefficient chart. Given a
zigzag in the possibly unbounded weak-dual coordinates of pseudocompact
dg algebras to a completed path model at the final endpoint, the output
is an actual zigzag in *ordinary* dg algebras. Its source is the
uncompleted algebraic h-adjunction to Λ; its target is the full delete.
There is no finite-dimensionality condition on Λ/ΛeΛ.
-/
noncomputable section
namespace HigherReconstruction.PCDual.Joint
open HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open HigherReconstruction.PCTensor.Words
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open scoped TensorProduct Classical
universe u
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R]
  [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  {X : HigherReconstruction.HAdjoin.Data k Λ} {I : Ideal R} {S : Ordinary.PC k}

open Ordinary HigherReconstruction.CompletedQuotient Unbounded

namespace Coeff
variable [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]

variable {T : PC k} {U V : Type u} {q : GradedQuiver U V} {e : U}
    (c : Coeff (IsLocalRing.maximalIdeal R) X S)
    (hc : Function.Bijective (scalar R X))
    (p : Raw.Zigzag (Raw.forget S) (Raw.forget T))
    (model : Path.Model q e T.data.pointed)

def firstArrow : DG.Arrow (Source.dg X) S.adjoin :=
  c.arrow hc (IsLocalRing.maximalIdeal_le_jacobson _)

def bridge : DG.Zigzag (Source.dg X) (Surviving.deleted model).dg :=
  (DG.Zigzag.fwd (.nil _) (c.firstArrow hc)).concat (p.deleted model)

def cohomology (n : ℤ) :
    (whole (Source.dg X).gr).H n ≃ₗ[k] (whole (Surviving.deleted model).dg.gr).H n :=
  (c.bridge hc p model).equiv n

theorem first_on_coeff (x : Λ) :
    (c.firstArrow hc).alg (X.i x) = c.inj x := c.eval_i x

theorem first_on_h :
    (c.firstArrow hc).alg X.hc = generator S := c.eval_h

#print axioms firstArrow
#print axioms bridge
#print axioms cohomology
#print axioms first_on_coeff
#print axioms first_on_h
end Coeff
end HigherReconstruction.PCDual.Joint
