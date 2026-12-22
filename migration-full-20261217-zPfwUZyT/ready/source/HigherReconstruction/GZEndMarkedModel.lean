import HigherReconstruction.GZEndAugmented
/-! # The named VdB model input on the fixed augmentation of original Λ
The first index is literally the chosen free summand of R×M. This interface
only records the output of VdB on the original augmented pseudocompact ring.
It does not package a proof of PC smoothness/CY or a final ordinary comparison. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal
open CompletedQuotient CompletedGinzburg Moser
open scoped Classical BigOperators
variable {k R M V : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Fintype V] {N : V → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (a : M ≃ₗ[R] ∀ i, N i)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 9500
local notation "Λ" => Module.End R (R × M)

omit [Module.Finite R M] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] in
theorem EndAugmented.total (D : EndAugmented (k:=k) a) :
    (∑ j, D.i (Pi.single j 1)) = 1 := by
  simp only [D.vertex]
  exact endMark_total a

/-- Output format of VdB Theorem 11.2.1(2), Lemma 11.3.1 and §10.3 on
this literal End ring. The weak-equivalence consequence is on the
original augmentation-preserving map before deletion. -/
def HasMarkedModel (D : EndAugmented (k:=k) a) : Prop :=
  letI := residueFinite res
  let X := (C R M).data k
  let v : Option V → Λ := fun i => D.i (Pi.single i 1)
  ∃ (J : Type) (fin : Fintype J) (q : GradedQuiver (Option V) J)
    (W : Moser.Series k J) (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q)),
    letI := fin
    Normal q W ∧
    (∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p = gradient q W j p) ∧
    (∀ i p, E.d (PCDual.GZ.Literal.single (q:=q) i [time i]) p = bracket q k Finset.univ i p) ∧
    ∃ F : OriginalArrow R E v,
      CompletedFiltration.QuasiIso ((F.zero X none D.free D.total).extend (start_single R X)).chain

/-- Use the same original ring, exactly the supplied section and same map,
without any replacement by an abstract ordinary-equivalent ring. -/
theorem HasMarkedModel.literal {D : EndAugmented (k:=k) a} (h : HasMarkedModel a res D) :
    HasLiteralPresentation M res := by
  letI := residueFinite res
  obtain ⟨J,ft,q,W,E,n,rev,tm,F,weak⟩ := h
  exact ⟨Option V,J,inferInstance,ft,q,none,W,E,_,n,rev,tm,F,D.free,D.total,weak⟩

theorem HasMarkedModel.full {D : EndAugmented (k:=k) a} (h : HasMarkedModel a res D) :
    FullPresentation M res :=
  (h.literal a res).full res

#print axioms HasMarkedModel.literal
#print axioms HasMarkedModel.full
end HigherReconstruction.FiniteQuotient.Recognition

