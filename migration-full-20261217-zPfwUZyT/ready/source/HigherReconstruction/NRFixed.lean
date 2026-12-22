import HigherReconstruction.NRBridge
import HigherReconstruction.PeifferNCCRCriterion

/-!
# The prescribed-φ criterion with ordinary nonpositive dg zigzags on the left
-/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open HHPrimitive PeifferLinear PeifferBridge TwoTerm
namespace Adjoined
open ResidueDual Series FiniteQuotient
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite

variable {T U : Type u} [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [IsLocalRing T] [IsLocalRing U]
  [IsNoetherianRing T] [IsNoetherianRing U]
  [IsAdicComplete (IsLocalRing.maximalIdeal T) T] [IsAdicComplete (IsLocalRing.maximalIdeal U) U]
  [IsDomain T] [IsDomain U]
  {G H : Type u} [AddCommGroup G] [AddCommGroup H]
  [Module k G] [Module k H] [Module T G] [Module U H]
  [IsScalarTower k T G] [IsScalarTower k U H]
  [Module.Finite T G] [Module.Finite U H]

  [Nontrivial G] [Nontrivial H] [IsEmpty (Corner T G)] [IsEmpty (Corner U H)]
open Standard PCDual PCDual.Ordinary PCDual.Joint PCDual.Handoff
set_option maxHeartbeats 1500000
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

variable (a : Inputs ((C T G).data k) T) (b : Inputs ((C U H).data k) U)
  (roots : Block.RootCondition k) (cos : COS.HasEnvelope a.transfer.M a.transfer.m)


include a b roots cos in
theorem ordinary_fixed
    (u₁ : (balanced ((C T G).data k)).Choice) (u₂ : (balanced ((C U H).data k)).Choice) :
    (∃ z : DG.Zigzag (Source.dg ((C T G).data k)) (Source.dg ((C U H).data k)),
      induced ((C T G).data k) ((C U H).data k) z = φ) ↔
      EqualCyclic ((C T G).data k) ((C U H).data k) φ
        (Standard.target k B.generator resT) (Standard.target k D.generator resU)
        (p.relabel (actual k)) (q.relabel (actual k)) u₁ u₂ :=
  (ordinary_iff ((C T G).data k) ((C U H).data k) φ).trans
    (fixed_phi φ B D resT resU p q a b roots cos u₁ u₂)

#print axioms ordinary_fixed
end Adjoined
end HigherReconstruction.PeifferBar
