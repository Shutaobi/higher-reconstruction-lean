import HigherReconstruction.PeifferGeometricCriterion
import HigherReconstruction.PeifferCechBuilt

/-! # Fixed φ with the full geometric coefficient chart built internally

The supplied local-duality comparison is now at the explicit Čech module
over the same local base. There is no choice of the cohomology module,
its actions, m-torsion proof, parameter algebra or inter-ring transport.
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
variable {Λ Γ : Type u} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
variable (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

open ResidueDual Series
attribute [local instance] Series.isLocal Series.isNoetherian

variable {T U : Type u} [CommRing T] [CommRing U]
  [Algebra k T] [Algebra k U] [IsLocalRing T] [IsLocalRing U]
  [IsNoetherianRing T] [IsNoetherianRing U]
  [IsAdicComplete (IsLocalRing.maximalIdeal T) T] [IsAdicComplete (IsLocalRing.maximalIdeal U) U]
  [Algebra T W.words.fragment.H0] [Algebra U Z.words.fragment.H0]
  [IsScalarTower k T W.words.fragment.H0] [IsScalarTower k U Z.words.fragment.H0]
  [Module.Finite T W.words.fragment.H0] [Module.Finite U Z.words.fragment.H0]
  {t : T} {u : U} (ht : t ∈ IsLocalRing.maximalIdeal T) (hu : u ∈ IsLocalRing.maximalIdeal U)
  [Module.Finite k (W.words.fragment.H0 ⧸ Series.fibre k W.words.fragment.H0 t)]
  [Module.Finite k (Z.words.fragment.H0 ⧸ Series.fibre k Z.words.fragment.H0 u)]


variable (resT : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))
  (resU : Function.Surjective (algebraMap k (U ⧸ IsLocalRing.maximalIdeal U)))
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : ResidueDual.Chart.Duality (Series.construct (k:=k) (A:=W.words.fragment.H0) ht).chart (Series.explicitChart (A:=W.words.fragment.H0) ht resT) (Kernel.actions s))
  (q : ResidueDual.Chart.Duality (Series.construct (k:=k) (A:=Z.words.fragment.H0) hu).chart (Series.explicitChart (A:=Z.words.fragment.H0) hu resU) (Kernel.actions r))

set_option maxHeartbeats 450000 in
theorem first_actual
    (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice) :
    windowOver W Z φ ↔
      EqualCyclic W Z φ (Series.construct (k:=k) (A:=W.words.fragment.H0) ht) (Series.construct (k:=k) (A:=Z.words.fragment.H0) hu) p q u₁ u₂ :=
  first_geometric W Z φ ht hu p q u₁ u₂

variable (a₃ : COS.ThreeData (presentation W)) (b₃ : COS.ThreeData (presentation Z))
  (roots : Block.RootCondition k)
  (cos : COS.HasEnvelope a₃.M a₃.m)


set_option maxHeartbeats 450000 in
include a₃ b₃ roots cos in
theorem full_actual
    (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice) :
    fullOver W Z φ ↔
      EqualCyclic W Z φ (Series.construct (k:=k) (A:=W.words.fragment.H0) ht) (Series.construct (k:=k) (A:=Z.words.fragment.H0) hu) p q u₁ u₂ :=
  (full_iff_window W Z φ a₃ b₃ roots T resT cos).trans
    (first_actual W Z φ ht hu resT resU p q u₁ u₂)

#print axioms first_actual
#print axioms full_actual
end Adjoined
end HigherReconstruction.PeifferBar

