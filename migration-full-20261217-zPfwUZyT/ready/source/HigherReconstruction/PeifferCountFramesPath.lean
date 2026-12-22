import HigherReconstruction.PeifferCountOriginal
import HigherReconstruction.PeifferCountTerminal
import HigherReconstruction.PeifferCountSmith
import HigherReconstruction.HHBarKoszulSpec

/-! # From the recovered point to the two genuinely unmarked rolled arrays
The original-field existence and one-arrow transport, and the comparison-
field uniqueness, are generic theorem inputs. The complex contact step is
deliberately displayed as the remaining implication, not asserted here. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar PrimeGrowth Periodic ContactDescent.Small
open Moser.AffineZariski
universe u v w z
variable {k I J R S : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6500


open Characteristic.K.HExt.Unary.Monomial.Graph.Angular ContactDescent.Small.Bridge
variable {K : Type v} [Field K] [CharZero K]
    (A : Type w) (B : Type z) [Field A] [Field B]

theorem reduced_specs [IsDomain R] [IsDomain S]
    (ext : Universal k K) (ch : ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{u,u} k) (step : Crossing.{u,u} k)
    (cmp : Uniqueness.{v,max v u} K)
    (read : E.ReadPoint F M)
    (roots : HHPrimitive.Block.RootCondition k) (d : Three R) (d' : Three S) :
    ∃ (f : MvPowerSeries (E.split M).normalized.residual K)
      (g : MvPowerSeries (F.split M).normalized.residual K)
      (b : (E.split M).normalized.residual → MvPowerSeries (E.split M).normalized.residual K)
      (c : (F.split M).normalized.residual → MvPowerSeries (F.split M).normalized.residual K),
      Reduced f g (E.split M).normalized.o.isSome b c ∧
      (∀ (X : Spec K (E.split M).normalized.residual A)
         (Y : Spec K (F.split M).normalized.residual B),
         X.h = f → Y.h = g → X.Square → Y.Square → X.Classify → Y.Classify →
         X.AtKoszul b → Y.AtKoszul c →
         Nonempty (X.Keller Y (E.split M).normalized.o.isSome)) ∧
      (Contact f g → Fintype.card (E.pairIndex M) = Fintype.card (F.pairIndex M) ∧
        Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) := by
  obtain ⟨f,g,b,c,p,r⟩ :=
    E.reduce_equation F M ext ch nul ex.existence step.transport read roots d d'
  refine ⟨f,g,b,c,p,?_,r⟩
  intro X Y x y s t a a' u v
  rw [← x,← y] at p
  exact X.keller_smith_reduced Y p cmp s t a a' u.map v.map

#print axioms reduced_specs
end HigherReconstruction.ResidueDual.Node.Chart.Equation

