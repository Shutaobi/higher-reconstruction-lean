import HigherReconstruction.PeifferNCCRCriterion
import HigherReconstruction.PeifferIsolatedSupport
import HigherReconstruction.PeifferFiniteOmega

/-! # Every prescribed ordinary isomorphism lifts in the isolated case
No identification of the bases and no compatibility with the power-series
parameters enters the statement.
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
open Standard
set_option maxHeartbeats 800000

attribute [local instance] neActual

variable (φ : (C T G).A k ≃ₐ[k] (C U H).A k) (h : FreeOff G {IsLocalRing.maximalIdeal T}) (l : FreeOff H {IsLocalRing.maximalIdeal U})
  (resT : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))
  (resU : Function.Surjective (algebraMap k (U ⧸ IsLocalRing.maximalIdeal U)))
  {s : (balanced ((C T G).data k)).Choice} {r : (balanced ((C U H).data k)).Choice}
  (p : ResidueDual.Chart.Duality (Standard.source k (isolated h).generator resT).chart
    (Standard.cech k (isolated h).generator resT) (pull (actual k) (Kernel.actions s)))
  (q : ResidueDual.Chart.Duality (Standard.source k (isolated l).generator resU).chart
    (Standard.cech k (isolated l).generator resU) (pull (actual k) (Kernel.actions r)))

variable (a : Inputs ((C T G).data k) T) (b : Inputs ((C U H).data k) U)
  (roots : Block.RootCondition k) (cos : COS.HasEnvelope a.transfer.M a.transfer.m)

include p q a b roots cos in
theorem fixed_isolated :
    fullOver ((C T G).data k) ((C U H).data k) φ := by
  haveI := isolated_finite k resT h
  apply (fixed_phi φ (isolated h) (isolated l) resT resU p q a b roots cos s r).mpr
  exact (Standard.target k (isolated h).generator resT).chart.orbit_zero
    (Standard.target k (isolated l).generator resU).chart φ _ _

#print axioms fixed_isolated
end Adjoined
end HigherReconstruction.PeifferBar

