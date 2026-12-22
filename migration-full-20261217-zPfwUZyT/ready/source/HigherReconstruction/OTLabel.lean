import HigherReconstruction.OTCoh
import HigherReconstruction.PeifferGeometricCriterion

/-!
# Re-label the actual cyclic submodule of HH³ onto any common chart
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
  (W : HAdjoin.Data k Λ)
variable (Z : HAdjoin.Data k Γ)
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

open ResidueDual Series
attribute [local instance] Series.isLocal Series.isNoetherian

section
variable (F : Series.Pack k W.words.fragment.H0) (G : Series.Pack k Z.words.fragment.H0)
variable {P : ResidueDual.Chart k F.R} {Q : ResidueDual.Chart k G.R}
  {s : (balanced W).Choice} {r : (balanced Z).Choice}
  (p : ResidueDual.Chart.Duality F.chart P (Kernel.actions s))
  (q : ResidueDual.Chart.Duality G.chart Q (Kernel.actions r))


def cyclicSet (u : (balanced W).Choice) : Set F.chart.actions.HH3 :=
  FixedPhi.cyclic (Subring.center F.R) (F.chart.actions.kappa (p.coefficients.cycle u))

variable {A : Type u} [Ring A] [Algebra k A]
    (K : Series.Pack k A)
    (a : W.words.fragment.H0 ≃ₐ[k] A) (b : Z.words.fragment.H0 ≃ₐ[k] A)
    (σ : A ≃ₐ[k] A)

def labeled (u : (balanced W).Choice) : Set K.chart.actions.HH3 :=
  F.chart.pushed K.chart a (cyclicSet W F p u)

theorem common_chart (u₁ : (balanced W).Choice) (u₂ : (balanced Z).Choice)
    (h : EqualCyclic W Z ((a.trans σ).trans b.symm) F G p q u₁ u₂) :
    K.chart.pushed K.chart σ (labeled W F p K a u₁) = labeled Z G q K b u₂ :=
  Parameter.orbit F.chart G.chart K.chart a b σ (cyclicSet W F p u₁) (cyclicSet Z G q u₂) h

#print axioms common_chart
end
end Adjoined
end HigherReconstruction.PeifferBar
