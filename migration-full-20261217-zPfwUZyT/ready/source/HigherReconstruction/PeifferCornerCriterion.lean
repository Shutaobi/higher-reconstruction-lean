import HigherReconstruction.PeifferDimensionCriterion
import HigherReconstruction.PeifferSingularSupport

/-! # Fixed-φ criteria on the actual endomorphism-ring quotient

The chosen bases, supports and parameters are internal. Locus.regular
is the external MCM local-freeness input; the explicit duality data are
those in PeifferARDuality. The full version, unlike the first-stage test,
still requires the separately named d=3 hypotheses.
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
  (C : Corner T G) (D : Corner U H) [Nontrivial (C.A k)] [Nontrivial (D.A k)]
  (φ : C.A k ≃ₐ[k] D.A k)
  (B : Locus T G) (F : Locus U H)
variable (resT : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))
  (resU : Function.Surjective (algebraMap k (U ⧸ IsLocalRing.maximalIdeal U)))
  {s : (balanced (C.data k)).Choice} {r : (balanced (D.data k)).Choice}
  (p : ResidueDual.Chart.Duality (Series.chosen resT (C.dim k B)).chart (Series.chosenChart resT (C.dim k B)) (Kernel.actions s))
  (q : ResidueDual.Chart.Duality (Series.chosen resU (D.dim k F)).chart (Series.chosenChart resU (D.dim k F)) (Kernel.actions r))

set_option maxHeartbeats 800000 in
theorem first_corner
    (u₁ : (balanced (C.data k)).Choice) (u₂ : (balanced (D.data k)).Choice) :
    windowOver (C.data k) (D.data k) φ ↔
      EqualCyclic (C.data k) (D.data k) φ (Series.chosen resT (C.dim k B)) (Series.chosen resU (D.dim k F)) p q u₁ u₂ :=
  first_pack (C.data k) (D.data k) φ (Series.chosen resT (C.dim k B)) (Series.chosen resU (D.dim k F)) p q u₁ u₂

variable (a₃ : COS.ThreeData (presentation (C.data k))) (b₃ : COS.ThreeData (presentation (D.data k)))
  (roots : Block.RootCondition k)
  (cos : COS.HasEnvelope a₃.M a₃.m)


set_option maxHeartbeats 800000 in
include a₃ b₃ roots cos in
theorem full_corner
    (u₁ : (balanced (C.data k)).Choice) (u₂ : (balanced (D.data k)).Choice) :
    fullOver (C.data k) (D.data k) φ ↔
      EqualCyclic (C.data k) (D.data k) φ (Series.chosen resT (C.dim k B)) (Series.chosen resU (D.dim k F)) p q u₁ u₂ :=
  (full_iff_window (C.data k) (D.data k) φ a₃ b₃ roots T resT cos).trans
    (first_corner C D φ B F resT resU p q u₁ u₂)

#print axioms first_corner
#print axioms full_corner
end Adjoined
end HigherReconstruction.PeifferBar

