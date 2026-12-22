import HigherReconstruction.PeifferIntrinsic
import HigherReconstruction.PeifferFiniteLength
/-! # The fixed-map criterion from two central parameters with finite closed fibres -/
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

section
variable (F : Series.Pack k W.words.fragment.H0) (G : Series.Pack k Z.words.fragment.H0)
variable {P : ResidueDual.Chart k F.R} {Q : ResidueDual.Chart k G.R}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : ResidueDual.Chart.Duality F.chart P (Kernel.actions s))
  (q : ResidueDual.Chart.Duality G.chart Q (Kernel.actions r))

def EqualCyclic
    (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice) : Prop :=
      (F.chart.intrinsic G.chart φ).change.transportEquiv '' FixedPhi.cyclic (Subring.center F.R) (F.chart.actions.kappa (p.coefficients.cycle u₁)) =
        FixedPhi.cyclic (Subring.center G.R) (G.chart.actions.kappa (q.coefficients.cycle u₂))

set_option maxHeartbeats 450000 in
theorem first_pack (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice) :
    windowOver W Z φ ↔ EqualCyclic W Z φ F G p q u₁ u₂ :=
  first_intrinsic W Z φ F.chart G.chart p q u₁ u₂

end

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


variable {P : ResidueDual.Chart k (Series.construct (k:=k) (A:=W.words.fragment.H0) ht).R} {Q : ResidueDual.Chart k (Series.construct (k:=k) (A:=Z.words.fragment.H0) hu).R}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : ResidueDual.Chart.Duality (Series.construct (k:=k) (A:=W.words.fragment.H0) ht).chart P (Kernel.actions s))
  (q : ResidueDual.Chart.Duality (Series.construct (k:=k) (A:=Z.words.fragment.H0) hu).chart Q (Kernel.actions r))

set_option maxHeartbeats 450000 in
theorem first_geometric
    (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice) :
    windowOver W Z φ ↔
      EqualCyclic W Z φ (Series.construct (k:=k) (A:=W.words.fragment.H0) ht) (Series.construct (k:=k) (A:=Z.words.fragment.H0) hu) p q u₁ u₂ :=
  first_pack W Z φ (Series.construct (k:=k) (A:=W.words.fragment.H0) ht) (Series.construct (k:=k) (A:=Z.words.fragment.H0) hu) p q u₁ u₂

variable (a₃ : COS.ThreeData (presentation W)) (b₃ : COS.ThreeData (presentation Z))
  (roots : Block.RootCondition k)
  (residue : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))
  (cos : COS.HasEnvelope a₃.M a₃.m)


include a₃ b₃ roots residue cos in
theorem full_geometric
    (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice) :
    fullOver W Z φ ↔
      EqualCyclic W Z φ (Series.construct (k:=k) (A:=W.words.fragment.H0) ht) (Series.construct (k:=k) (A:=Z.words.fragment.H0) hu) p q u₁ u₂ :=
  (full_iff_window W Z φ a₃ b₃ roots T residue cos).trans
    (first_geometric W Z φ ht hu p q u₁ u₂)

#print axioms first_geometric
#print axioms full_geometric
end Adjoined
end HigherReconstruction.PeifferBar

