import HigherReconstruction.HR67OriginalMarkedSingleCurveModelFromHZero
import HigherReconstruction.JCRaw

/-! Exact marked input on each side of the listed branch of §7.8.
No conclusion is imposed on the map induced by the resulting
ordinary zigzag relative to a prescribed stable isomorphism. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open PCDual.Handoff PCDual.GZ.Jacobi
open HigherReconstruction.PeifferBar.Adjoined
open CompletedQuotient CompletedGinzburg Moser
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open scoped Classical BigOperators

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (a : M ≃ₗ[R] ∀ _ : Unit, M)
    (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))

local notation "Λ" => Module.End R (R × M)
local notation "𝓂" => maximalIdeal R

/-- Data on the same chosen two-vertex End augmentation, prior to any
ordinary deletion. The independently named model witnesses the
literal PC comparison, not the ordinary zigzag after deletion. -/
structure OriginalSingleCurveHZeroInput (D : EndAugmented (k:=k) a) where
  J : Type
  fin : Fintype J
  q : GradedQuiver (Option Unit) J
  W : Moser.Series k J
  E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q)
  normal : letI := fin; Normal q W
  reverse_rule : letI := fin
    ∀ j p, E.d (PCDual.GZ.Literal.single (q:=q) (q.dst j) [reverse j]) p = gradient q W j p
  time_rule : letI := fin
    ∀ i p, E.d (PCDual.GZ.Literal.single (q:=q) i [time i]) p = bracket q k Finset.univ i p
  α : (hZeroAlgebra E).T ≃ₐ[k] Λ
  cont : @Continuous _ _ (JetQuotient.quotientTopology (boundariesZero E)) (adicBasis 𝓂 Λ).topology α
  marked : ∀ i, α ((boundariesZero E).mkQ (degreeProjection 0 (chart.values (vertex i)))) =
    D.i (Pi.single i 1)
  model :
    letI := residueFinite res
    Raw.Zigzag (Raw.forget (Canonical.start R ((C R M).data k))) (Raw.forget (E.differential.pc none))

theorem OriginalSingleCurveHZeroInput.extension {D : EndAugmented (k:=k) a}
    (P : OriginalSingleCurveHZeroInput a res D) :
    Jacobi.Extension.Model (Source.dg ((C R M).data k)) := by
  letI : Fintype P.J := P.fin
  exact originalMarkedSingleCurveModelFromHZero a res D P.q P.W P.E
    P.normal P.reverse_rule P.time_rule P.α P.cont P.marked P.model

variable {U N : Type} [CommRing U] [Algebra k U] [AddCommGroup N] [Module U N]
    [Module k N] [IsScalarTower k U N] [Module.Finite U N]
    [IsLocalRing U] [IsNoetherianRing U] [IsAdicComplete (maximalIdeal U) U]
    (a' : N ≃ₗ[U] ∀ _ : Unit, N)
    (res' : Function.Surjective (algebraMap k (U ⧸ maximalIdeal U)))

/-- The listed argument compares these two original ordinary dg
quotients, using their specified H⁰ maps in the construction of the
models. The conclusion records the induced map, not a readback of φ. -/
theorem originalMarkedListedZigzagFromHZero [CharZero k]
    {D : EndAugmented (k:=k) a} {D' : EndAugmented (k:=k) a'}
    (P : OriginalSingleCurveHZeroInput a res D)
    (Q : OriginalSingleCurveHZeroInput a' res' D')
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (listed : Single.Listed k (Stable R M)) (φ : Stable R M ≃ₐ[k] Stable U N) :
    ∃ z : DG.Zigzag (Source.dg ((C R M).data k)) (Source.dg ((C U N).data k)),
      fullOver ((C R M).data k) ((C U N).data k)
        (induced ((C R M).data k) ((C U N).data k) z) := by
  have hs := listed_change (Standard.actual (T:=R) (M:=M) k) listed
  exact listed_over ((C R M).data k) ((C U N).data k) ch nul hs
    (OriginalSingleCurveHZeroInput.extension a res P)
    (OriginalSingleCurveHZeroInput.extension a' res' Q)
    (HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.stated φ)

#print axioms OriginalSingleCurveHZeroInput.extension
#print axioms originalMarkedListedZigzagFromHZero
end HigherReconstruction.FiniteQuotient.Recognition
end
