import HigherReconstruction.PeifferJetTransfer
import HigherReconstruction.PeifferContactEquation

/-! # Entry to the actual normalized residual equations of §5.3
The contact witness in the scalar extension is a premise, not
a consequence of the unmarked dg zigzag proved in this file. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar PrimeGrowth Periodic
universe u
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6500

open Moser.AffineZariski

universe a v
variable (k₀ : Type a) (K : Type v) [Field k₀] [Field K] [Algebra k₀ k] [Algebra k₀ K]
  (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (read : E.ReadPoint F M)
  (f : MvPowerSeries (E.split M).normalized.residual k₀)
  (g : MvPowerSeries (F.split M).normalized.residual k₀)
  (align : MvPowerSeries.map (algebraMap k₀ k) f = (E.split M).normalized.h)
  (align' : MvPowerSeries.map (algebraMap k₀ k) g = (F.split M).normalized.h)
  (h : Contact (MvPowerSeries.map (algebraMap k₀ K) f)
      (MvPowerSeries.map (algebraMap k₀ K) g))

include ch nul read align align' h in
theorem of_extension : E.ResidualContact F M := by
  have p := ContactDescent.transfer k₀ k K ch nul read.1 f g h
  rw [align,align'] at p
  exact p

include ch nul read align align' h in
theorem from_extension [IsDomain R] [IsDomain S]
    (roots : HHPrimitive.Block.RootCondition k) (d : Three R) (d' : Three S) :
    Fintype.card (E.pairIndex M) = Fintype.card (F.pairIndex M) ∧
    Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S) :=
  E.finish F M roots d d' read (E.of_extension F M k₀ K ch nul read f g align align' h)

#print axioms of_extension
#print axioms from_extension
end HigherReconstruction.ResidueDual.Node.Chart.Equation

