import HigherReconstruction.PeifferChooseParameter
import HigherReconstruction.PeifferActualCriterion

/-! # Support dimension at most one suffices to form the full fixed-φ criterion

The parameter, complete DVR, coefficient lattice, transport and Čech group
are all built here from the support bound. There is no finiteness hypothesis
on a chosen parameter fibre or choice of a parameter in the terminal theorem.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open IsLocalRing CompletedBarAdicTower CompletedBarFiniteModuleJets CompletedBarFiniteRingJets
universe u
variable {k A T : Type u} [Field k] [Ring A] [Algebra k A]
  [CommRing T] [Algebra k T] [Algebra T A] [IsScalarTower k T A]
  [IsLocalRing T] [IsNoetherianRing T] [Module.Finite T A]

variable [IsAdicComplete (maximalIdeal T) T]

def chosen (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (dim : DimOne (supportIdeal T A)) : Pack k A :=
  let t := chooseParameter res dim
  letI := t.closed
  construct t.ht

def chosenChart (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (dim : DimOne (supportIdeal T A)) : Chart k (chosen res dim).R :=
  let t := chooseParameter res dim
  letI := t.closed
  explicitChart (A:=A) t.ht res

end HigherReconstruction.ResidueDual.Series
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

variable (resT : Function.Surjective (algebraMap k (T ⧸ IsLocalRing.maximalIdeal T)))
  (resU : Function.Surjective (algebraMap k (U ⧸ IsLocalRing.maximalIdeal U)))
  (dimW : DimOne (supportIdeal T W.words.fragment.H0))
  (dimZ : DimOne (supportIdeal U Z.words.fragment.H0))
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : ResidueDual.Chart.Duality (Series.chosen resT dimW).chart (Series.chosenChart resT dimW) (Kernel.actions s))
  (q : ResidueDual.Chart.Duality (Series.chosen resU dimZ).chart (Series.chosenChart resU dimZ) (Kernel.actions r))

set_option maxHeartbeats 450000 in
theorem first_dim
    (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice) :
    windowOver W Z φ ↔
      EqualCyclic W Z φ (Series.chosen resT dimW) (Series.chosen resU dimZ) p q u₁ u₂ :=
  first_pack W Z φ (Series.chosen resT dimW) (Series.chosen resU dimZ) p q u₁ u₂

variable (a₃ : COS.ThreeData (presentation W)) (b₃ : COS.ThreeData (presentation Z))
  (roots : Block.RootCondition k)
  (cos : COS.HasEnvelope a₃.M a₃.m)


set_option maxHeartbeats 450000 in
include a₃ b₃ roots cos in
theorem full_dim
    (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice) :
    fullOver W Z φ ↔
      EqualCyclic W Z φ (Series.chosen resT dimW) (Series.chosen resU dimZ) p q u₁ u₂ :=
  (full_iff_window W Z φ a₃ b₃ roots T resT cos).trans
    (first_dim W Z φ resT resU dimW dimZ p q u₁ u₂)

#print axioms first_dim
#print axioms full_dim
end Adjoined
end HigherReconstruction.PeifferBar

