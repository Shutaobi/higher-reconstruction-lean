import HigherReconstruction.HHBarMonoDual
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

/-! Shifted monomials span the entire Laurent exterior algebra, not merely a
single constant coefficient or a degree-zero subalgebra. -/

namespace Palette
variable (P : Palette k I)

abbrev whole := Submodule.span k (Set.range P.even)

theorem span_term {z : Exterior k I} (hz : z ∈ Submodule.span k P.S) (j : ℤ) :
    period k j • z ∈ P.whole := by
  induction hz using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨(⟨z,hz⟩,j),rfl⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    rw [smul_comm]
    exact Submodule.smul_mem _ r ha

theorem span_word (v : List I) (r : Periodic k) : r • wedge k v ∈ P.whole := by
  induction r using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add a b ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
  | single j t =>
    have e : AddMonoidAlgebra.single j t = t • period k j := by
      rw [period, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [e, smul_assoc]
    exact Submodule.smul_mem _ _ (P.span_term (P.span (Set.mem_range_self v)) j)

theorem span_all : ⊤ ≤ P.whole := by
  intro x _
  refine (evenLayers k I).all (fun z => z ∈ P.whole) x ?_ (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _)
  intro a z hz
  have h : ∀ r : Periodic k, r • z ∈ P.whole := by
    refine exact_induction (fun y => ∀ r : Periodic k, r • y ∈ P.whole)
      (show z ∈ exactX k I a from hz) (fun w _ => P.span_word w) ?_ ?_ ?_
    · intro r;rw [smul_zero];exact Submodule.zero_mem _
    · intro u v hu hv r;rw [smul_add];exact Submodule.add_mem _ (hu r) (hv r)
    · intro t q hq r;rw [← mul_smul];exact hq _
  simpa using h 1

def basic : Module.Basis (P.S × ℤ) k (Exterior k I) := Module.Basis.mk P.independent P.span_all

theorem basic_eq (x : P.S × ℤ) : P.basic x = P.even x := Module.Basis.mk_apply _ _ _

def evenFrame : Frame (evenWeights k I) where
  B := P.S × ℤ
  basis := P.basic
  e x := P.size x.1
  g := Unfold.wt false P.g
  order x := by rw [P.basic_eq]; exact P.even_order x
  degree x := by
    rw [P.basic_eq, show Unfold.wt false P.g x + 1 = 2*x.2+(P.size x.1:ℤ) by
      simp only [Unfold.wt, g, step]; omega]
    exact P.even_weight x
  u := (P.u,0)
  one := by
    rw [P.basic_eq]
    exact one_smul (Periodic k) (1:Exterior k I)

end Palette
#print axioms Palette.span_all
#print axioms Palette.evenFrame
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
