import HigherReconstruction.HHBarDiscGenerator
import HigherReconstruction.HHBarDiscOrder
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! A coefficientwise, fully symmetrized HKR leg suffices for
all-arity disc reconstruction. The normalized term is evaluated rather
than assumed to be its own commutative coefficient. -/

namespace Palette
open Unfold

variable (T : Palette k I) {m : List T.S → Letters k T.S}
    {h : MvPowerSeries I k}

def OrderedFirst (m : List T.S → Letters k T.S) (h : MvPowerSeries I k) : Prop :=
  ∀ α : I →₀ ℕ, 3 ≤ α.degree → ∃ d : Fin α.degree → I, Smith.ind d = α ∧
    ∀ a : Fin α.degree → I, Smith.ind a = α →
      m ((List.ofFn a).map T.gen) = Finsupp.single T.u
        (-(MvPowerSeries.coeff α h) * Smith.symmetric k d a)

theorem disc_left (hm : T.Minimal m)
    (h₀ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ 3) (s : T.OrderedFirst m h) :
    T.Potential m (-h) := by
  have L (α : I →₀ ℕ) (e : α.degree < 3) (b : T.S) :
      MvPowerSeries.coeff α (Smith.disc m T.axis b) = 0 :=
    Smith.lower_vanish hm.zero (T.eval_anti hm) α e b
  constructor
  · apply MvPowerSeries.ext
    intro α
    rw [map_neg]
    by_cases e : α.degree < 3
    · rw [L α e, Smith.cubic h₀ α e, neg_zero]
    obtain ⟨d,dα,H⟩ := s α (by omega)
    refine Smith.coeff_sum m _ T.u α d dα _ ?_
    intro a aα
    rw [T.gen_taylor m (v:=List.ofFn a) (by
        intro q
        have p := congrArg List.length q
        rw [List.length_ofFn,List.length_nil] at p
        omega),
      H a aα,Finsupp.single_eq_same]
  · intro b hb
    apply MvPowerSeries.ext
    intro α
    rw [map_zero]
    by_cases e : α.degree < 3
    · exact L α e _
    obtain ⟨d,dα,H⟩ := s α (by omega)
    refine Smith.coeff_sum m _ b α d dα _ ?_
    intro a aα
    rw [T.gen_taylor m (v:=List.ofFn a) (by
        intro q
        have p := congrArg List.length q
        rw [List.length_ofFn,List.length_nil] at p
        omega),
      H a aα,Finsupp.single_eq_of_ne hb,zero_mul]

end Palette
#print axioms Palette.disc_left
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
