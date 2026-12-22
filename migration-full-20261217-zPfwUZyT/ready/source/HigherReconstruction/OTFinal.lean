import HigherReconstruction.OTLabel
import HigherReconstruction.OTAction
import HigherReconstruction.NWOrbit

/-!
# §7.3: for the same σ, the two labeled submodules agree inside HH³(A,ω_A)
-/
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
set_option maxHeartbeats 2500000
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
    (f : FullPresentation G resT) (g : FullPresentation H resU)

include hw hom ch nul f g in
theorem common_hh3_orbit
    (u₁ : (balanced ((C T G).data k)).Choice) (u₂ : (balanced ((C U H).data k)).Choice) :
    Nonempty (Series.Pack k A) ∧
    ∃ (z : DG.Zigzag (Source.dg ((C T G).data k)) (Source.dg ((C U H).data k))) (σ : A ≃ₐ[k] A),
      induced ((C T G).data k) ((C U H).data k) z = (α.trans σ).trans β.symm ∧
      ∀ K : Series.Pack k A,
        K.chart.pushed K.chart σ
          (labeled ((C T G).data k) (Standard.target k B.generator resT)
            (p.relabel (actual k)) K α u₁) =
          labeled ((C U H).data k) (Standard.target k D.generator resU)
            (q.relabel (actual k)) K β u₂ := by
  obtain ⟨z,σ,eq,_,h⟩ := homogeneous_orbit B D resT resU p q α β ρ hw hom ch nul f g u₁ u₂
  refine ⟨⟨(Standard.target k B.generator resT).relabel α⟩,z,σ,eq,fun K => ?_⟩
  exact common_chart ((C T G).data k) ((C U H).data k)
    (Standard.target k B.generator resT) (Standard.target k D.generator resU)
    (p.relabel (actual k)) (q.relabel (actual k)) K α β σ u₁ u₂ h

#print axioms common_hh3_orbit
end HigherReconstruction.PeifferBar.Adjoined
