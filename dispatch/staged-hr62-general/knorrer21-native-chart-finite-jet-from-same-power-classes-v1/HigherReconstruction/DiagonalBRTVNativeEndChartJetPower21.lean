import HigherReconstruction.DiagonalCoordinatePowerJetModule21
import HigherReconstruction.DiagonalBRTVLiteral
import HigherReconstruction.DiagonalDGAClasses

/-! The same literal Fold label reaches the same total-degree module
jet from both sides of its original chart. The only hypothesis is
vanishing of the given variable powers on its actual mapped classes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open DiagonalClasses (cycles cls exacts onCycles)
universe u
variable {k I : Type u} [Field k] {F : P k I}

abbrev nativePChartEnd21 (Q : Label F) :=
  Characteristic.Upper.H (castProbe Q) (castProbe Q)

abbrev nativeLiteralChartEnd21 (Q : Label F) :=
  (literal (algebraMap k (P k I)) F).dg.hom Q Q

private abbrev nativeChartChain21 (Q : Label F) :=
  (chart (algebraMap k (P k I)) F).forward.f Q Q

def nativeEndChartCohom21 (Q : Label F) (n : ℤ) :
    DiagonalClasses.H (nativePChartEnd21 Q) n ≃+
      DiagonalClasses.H (nativeLiteralChartEnd21 Q) n :=
  (DiagonalDGA.reduceH (algebraMap k (P k I)) (nativePChartEnd21 Q) n).trans
    ((DiagonalClasses.iso (nativeChartChain21 Q)
      ((chart (algebraMap k (P k I)) F).forward.quasi Q Q) n).toAddEquiv)

theorem nativeEndChartCohom_cls21 (Q : Label F) (n : ℤ)
    (z : cycles (nativePChartEnd21 Q) n) :
    nativeEndChartCohom21 Q n (cls (nativePChartEnd21 Q) n z) =
      cls (nativeLiteralChartEnd21 Q) n (onCycles (nativeChartChain21 Q) n
        (DiagonalDGA.reduceCycle (algebraMap k (P k I)) z)) := by
  change DiagonalClasses.iso (nativeChartChain21 Q)
      ((chart (algebraMap k (P k I)) F).forward.quasi Q Q) n
      (DiagonalDGA.reduceH (algebraMap k (P k I)) (nativePChartEnd21 Q) n
        (cls (nativePChartEnd21 Q) n z)) = _
  rw [DiagonalDGA.reduceH_cls,DiagonalClasses.iso_cls]

theorem nativeEndChartPowers_kill21 (Q : Label F) (n : ℤ) (e : I → ℕ)
    (h : ∀ (i : I) (z : cycles (nativePChartEnd21 Q) n),
      cls (nativeLiteralChartEnd21 Q) n (onCycles (nativeChartChain21 Q) n
        (DiagonalDGA.reduceCycle (algebraMap k (P k I))
          (((MvPowerSeries.X i : P k I) ^ e i) • z))) = 0) :
    ∀ (i : I) (x : DiagonalClasses.H (nativePChartEnd21 Q) n),
      ((MvPowerSeries.X i : P k I) ^ e i) • x = 0 := by
  intro i x
  obtain ⟨z,rfl⟩ := (exacts (nativePChartEnd21 Q) n).mkQ_surjective x
  apply (nativeEndChartCohom21 Q n).injective
  rw [map_zero, ← map_smul, nativeEndChartCohom_cls21]
  exact h i z

variable [Fintype I]

theorem nativeEndChartJetReduction_bijective21 (Q : Label F) (n : ℤ) (e : I → ℕ)
    (h : ∀ (i : I) (z : cycles (nativePChartEnd21 Q) n),
      cls (nativeLiteralChartEnd21 Q) n (onCycles (nativeChartChain21 Q) n
        (DiagonalDGA.reduceCycle (algebraMap k (P k I))
          (((MvPowerSeries.X i : P k I) ^ e i) • z))) = 0) :
    Function.Bijective
      ((CompletedBarFiniteModuleJets.moduleReduction (P k I)
        (DiagonalClasses.H (nativePChartEnd21 Q) n)
        (IsLocalRing.maximalIdeal (P k I)) (Projector.coordinatePowerJetOrder21 e))
       ∘ (nativeEndChartCohom21 Q n).symm) :=
  (Projector.coordinatePowerJet_reduction_bijective21 e
    (nativeEndChartPowers_kill21 Q n e h)).comp (nativeEndChartCohom21 Q n).symm.bijective

#print axioms nativeEndChartCohom21
#print axioms nativeEndChartCohom_cls21
#print axioms nativeEndChartPowers_kill21
#print axioms nativeEndChartJetReduction_bijective21
end HigherReconstruction.PointRecovery.Morita.Z2
end
