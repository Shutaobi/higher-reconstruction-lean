import HigherReconstruction.GZLiteralNCCROrbit
import HigherReconstruction.D5GeoOrbitClass

/-! The second and third mathematical clauses of Theorem 7.5 on the two original
marked orders, conditional on their actual augmented VdB models and duality.
Neither the common Hochschild chart nor a comparison automorphism is supplied. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open PCDual.GZ.Jacobi.Weights
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open HHPrimitive PeifferLinear PeifferBridge TwoTerm
open FiniteQuotient.Recognition
variable {k : Type} [Field k]
open ResidueDual Series FiniteQuotient
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite

variable {T U : Type} [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [IsLocalRing T] [IsLocalRing U]
  [IsNoetherianRing T] [IsNoetherianRing U]
  [IsAdicComplete (IsLocalRing.maximalIdeal T) T] [IsAdicComplete (IsLocalRing.maximalIdeal U) U]
  [IsDomain T] [IsDomain U]
  {G H : Type} [AddCommGroup G] [AddCommGroup H]
  [Module k G] [Module k H] [Module T G] [Module U H]
  [IsScalarTower k T G] [IsScalarTower k U H]
  [Module.Finite T G] [Module.Finite U H]

  [Nontrivial G] [Nontrivial H] [IsEmpty (Corner T G)] [IsEmpty (Corner U H)]
open Standard
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

attribute [local instance] neActual

variable (φ : (C T G).A k ≃ₐ[k] (C U H).A k) (B : Locus T G) (D : Locus U H)
  (resT : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))
  (resU : Function.Surjective (algebraMap k (U ⧸ IsLocalRing.maximalIdeal U)))
  {s : (balanced ((C T G).data k)).Choice} {r : (balanced ((C U H).data k)).Choice}
  (p : ResidueDual.Chart.Duality (Standard.source k B.generator resT).chart
    (Standard.cech k B.generator resT) (pull (actual k) (Kernel.actions s)))
  (q : ResidueDual.Chart.Duality (Standard.source k D.generator resU).chart
    (Standard.cech k D.generator resU) (pull (actual k) (Kernel.actions r)))


variable {A L : Type} [Ring A] [Algebra k A] [Fintype L] [CharZero k]
    (α : (C T G).A k ≃ₐ[k] A) (β : (C U H).A k ≃ₐ[k] A)
    (ρ : MinPres k L A) {w : L → ℕ} (hw : ∀ j, 0 < w j)
    (hom : Homogeneous w (Chain.kernel ρ)) (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (f : HasLiteralPresentation G resT) (g : HasLiteralPresentation H resU)

open D5Contact.Formal.Geometry

include hw hom ch nul f g in
/-- The same ordinary comparison that identifies the two original derived
quotients puts their marked Peiffer lines into one orbit. The chart on A is
obtained from the left original algebra and its given H⁰ marking. -/
theorem originalHomogeneousOrbitOfLiteralPresentations75
    (u₁ : (balanced ((C T G).data k)).Choice)
    (u₂ : (balanced ((C U H).data k)).Choice) :
    let W := (C T G).data k
    let Z := (C U H).data k
    let F := Standard.target k B.generator resT
    let Q := Standard.target k D.generator resU
    let E := First.common W F α
    ∃ (z : DG.Zigzag (Source.dg W) (Source.dg Z)) (σ : A ≃ₐ[k] A),
      induced W Z z = (α.trans σ).trans β.symm ∧
      fullOver W Z ((α.trans σ).trans β.symm) ∧
      E.chart.phiStar E.chart σ 3 ''
        First.marked W F (p.relabel (actual k)) u₁ E α =
        First.marked Z Q (q.relabel (actual k)) u₂ E β := by
  let W := (C T G).data k
  let Z := (C U H).data k
  let F := Standard.target k B.generator resT
  let Q := Standard.target k D.generator resU
  let E := First.common W F α
  obtain ⟨z,σ,hz,hfull,hκ⟩ :=
    homogeneous_literal_orbit B D resT resU p q α β ρ hw hom ch nul f g u₁ u₂
  refine ⟨z,σ,hz,hfull,?_⟩
  exact (First.transport W Z F Q (p.relabel (actual k)) (q.relabel (actual k))
    u₁ u₂ E α β σ).mpr hκ

#print axioms originalHomogeneousOrbitOfLiteralPresentations75
end HigherReconstruction.PeifferBar.Adjoined
