import HigherReconstruction.PeifferCountReduction
import HigherReconstruction.PeifferContactEquation
/-! # §5.3: reduction to one unmarked common minimal comparison over K.
No use of a formula for the number of variables of a hypersurface as
input: it is recovered from the actual point by the preceding readout. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar PrimeGrowth Periodic ContactDescent.Small
open Moser.AffineZariski
universe u v
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6500

variable {K : Type v} [Field K] (ext : Universal k K)
  (ch : ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (ex : Existence k (E.split M).normalized.residual)
  (along : Along k (E.split M).normalized.residual (F.split M).normalized.residual)
  (read : E.ReadPoint F M)

include ext ch nul ex along read in
theorem reduce_residual :
    ∃ (f : MvPowerSeries (E.split M).normalized.residual K)
      (g : MvPowerSeries (F.split M).normalized.residual K)
      (b : (E.split M).normalized.residual → MvPowerSeries (E.split M).normalized.residual K)
      (c : (F.split M).normalized.residual → MvPowerSeries (F.split M).normalized.residual K),
      Reduced f g (E.split M).normalized.o.isSome b c ∧
      (Contact f g → E.ResidualContact F M) := by
  obtain ⟨card,parity,sp,db,sq,dc,z⟩ := read
  rw [← parity] at z
  exact reduce_point ext ch nul ex along card sp db sq dc z

include ext ch nul ex along read in
theorem reduce_equation [IsDomain R] [IsDomain S]
    (roots : HHPrimitive.Block.RootCondition k) (d : Three R) (d' : Three S) :
    ∃ (f : MvPowerSeries (E.split M).normalized.residual K)
      (g : MvPowerSeries (F.split M).normalized.residual K)
      (b : (E.split M).normalized.residual → MvPowerSeries (E.split M).normalized.residual K)
      (c : (F.split M).normalized.residual → MvPowerSeries (F.split M).normalized.residual K),
      Reduced f g (E.split M).normalized.o.isSome b c ∧
      (Contact f g → Fintype.card (E.pairIndex M) = Fintype.card (F.pairIndex M) ∧
        Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) := by
  obtain ⟨f,g,b,c,t,a⟩ := E.reduce_residual F M ext ch nul ex along read
  exact ⟨f,g,b,c,t,fun p => E.finish F M roots d d' read (a p)⟩

#print axioms reduce_residual
#print axioms reduce_equation
end HigherReconstruction.ResidueDual.Node.Chart.Equation

