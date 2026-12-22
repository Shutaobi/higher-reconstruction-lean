import HigherReconstruction.GZLiteralOriginal
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor Moser
open Ordinary Unbounded Joint
open PCTensor.Words PCTensor.Bar PCTensor.Faces
open CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower CompletedBarAdicProducts
open scoped Classical TensorProduct
universe u
variable {k I J R Λ : Type u} [Field k] [Fintype I] [Fintype J] {q : GradedQuiver I J}
    [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R Λ]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
variable (R) (X : HAdjoin.Data k Λ) (e : I)
    (E : CoefficientDifferential (k:=k) (gamma q))

theorem ordinary_ginzburg_original
    (hc : Function.Bijective (scalar R X)) (W : Series k J)
    (normal : Normal q W)
    (hrev : ∀ a p, E.d (single (q:=q) (q.dst a) [reverse a]) p = gradient q W a p)
    (htime : ∀ i p, E.d (single (q:=q) i [time i]) p = bracket q k Finset.univ i p)
    {v : I → Λ} (F : OriginalArrow R E v) (free : v e = X.e) (complete : (∑ i, v i) = 1)
    (weak : QuasiIso ((F.zero X e free complete).extend (start_single R X)).chain) :
    Normal q W ∧ Normal q (cut q e W) ∧
      (∀ n, trace k J (cut q e W n) = eraseCyc (survives q e) k (trace k J (W n))) ∧
      ∃! S : Target q e (cut q e W), Nonempty (DG.Zigzag (Source.dg X) S.dg) :=
  ordinary_ginzburg_degree_zero R X e E hc W normal hrev htime (F.zero X e free complete) weak

#print axioms ordinary_ginzburg_original
end HigherReconstruction.PCDual.GZ.Literal

