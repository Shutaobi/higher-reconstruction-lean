import HigherReconstruction.GZLiteralContinuity
import HigherReconstruction.GZMarkedSource
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open Ordinary Unbounded Joint
open PCTensor.Words PCTensor.Bar PCTensor.Faces
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower CompletedBarAdicProducts
open scoped Classical TensorProduct
universe u
variable {k I J R Λ : Type u} [Field k] [Fintype J] {q : GradedQuiver I J}
    [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
variable (R) (X : HAdjoin.Data k Λ) (e : I)
    (E : CoefficientDifferential (k:=k) (gamma q))

theorem ordinary_ginzburg_literal
    (hc : Function.Bijective (scalar R X)) (W : Series k J)
    (normal : Normal q W)
    (hrev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (htime : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)
    (F : CoefficientArrow E e (Canonical.start R X)) (weak : QuasiIso F.chain) :
    Normal q W ∧ Normal q (cut q e W) ∧
      (∀ n, trace k J (cut q e W n) = eraseCyc (survives q e) k (trace k J (W n))) ∧
      ∃! S : Target q e (cut q e W), Nonempty (DG.Zigzag (Source.dg X) S.dg) :=
  ordinary_ginzburg_of_marked_arrow R X (presentation e E W normal hrev htime) hc (F.raw weak)

#print axioms ordinary_ginzburg_literal
end HigherReconstruction.PCDual.GZ.Literal

