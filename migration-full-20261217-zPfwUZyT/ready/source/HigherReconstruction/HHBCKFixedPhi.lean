import HigherReconstruction.HHBCKGeometric
import HigherReconstruction.PeifferNCCRCriterion

/-! The fixed-φ criterion from categorical BCL, ordinary third projectivity,
and local duality on the honest derived category. No hypothesis is an
Ext-preserving correspondence or a factorization on the normalized bar. -/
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
open Standard
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

attribute [local instance] neActual

variable (φ : (C T G).A k ≃ₐ[k] (C U H).A k) (B : Locus T G) (D : Locus U H)
  (resT : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))
  (resU : Function.Surjective (algebraMap k (U ⧸ IsLocalRing.maximalIdeal U)))
  {s : (balanced ((C T G).data k)).Choice} {r : (balanced ((C U H).data k)).Choice}
  (p : ResidueDual.Chart.Duality (Standard.source k B.generator resT).chart
    (Standard.cech k B.generator resT) (pull (actual k) (Kernel.actions s)))
  (q : ResidueDual.Chart.Duality (Standard.source k D.generator resU).chart
    (Standard.cech k D.generator resU) (pull (actual k) (Kernel.actions r)))

variable (a : NativeInput ((C T G).data k) T) (b : NativeInput ((C U H).data k) U)
  (bcl : NCCR.BCL.NativeBCL k)
  (iw₁ : NCCR.DerivedMatlisCY k (Module.End T (T × G)) T a.E)
  (iw₂ : NCCR.DerivedMatlisCY k (Module.End U (U × H)) U b.E)
  (roots : Block.RootCondition k) (cos : COS.HasEnvelope a.transfer.M a.transfer.m)

include a b bcl iw₁ iw₂ roots cos in
theorem native_fixed_phi
    (u₁ : (balanced ((C T G).data k)).Choice) (u₂ : (balanced ((C U H).data k)).Choice) :
    fullOver ((C T G).data k) ((C U H).data k) φ ↔
      EqualCyclic ((C T G).data k) ((C U H).data k) φ
        (Standard.target k B.generator resT) (Standard.target k D.generator resU) (p.relabel (actual k)) (q.relabel (actual k)) u₁ u₂ :=
  fixed_phi φ B D resT resU p q (a.ordinary bcl iw₁).inputs (b.ordinary bcl iw₂).inputs roots cos u₁ u₂

#print axioms native_fixed_phi
end Adjoined
end HigherReconstruction.PeifferBar
end
