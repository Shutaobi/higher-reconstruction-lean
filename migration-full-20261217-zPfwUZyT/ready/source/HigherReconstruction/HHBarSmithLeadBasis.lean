import HigherReconstruction.HHBarSmithLeadWords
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

/-! T.S, with Laurent powers forgotten, is a genuine basis of
Λₖ(k^I). This is the same ungraded exterior space appearing in Π₁. -/
open KoszulModel.SmithPi (E₀)
namespace Palette
variable (T : Palette k I)

def encode : Letters k T.S →ₗ[k] E₀ k I :=
  Finsupp.linearCombination k (fun i => down k I i.val)

def decode : E₀ k I →ₗ[k] Letters k T.S :=
  forget.comp (T.basic.repr.toLinearMap.comp (up k I))

theorem encode_single (i : T.S) (r : k) :
    T.encode (Finsupp.single i r) = r • down k I i.val :=
  Finsupp.linearCombination_single k r i

theorem decode_word (i : T.S) :
    T.decode (down k I i.val) = Finsupp.single i 1 := by
  have p : up k I (down k I i.val) = i.val := by
    rw [← T.word_eq i,up_down_word]
  have h : T.basic (i,0) = i.val := by
    rw [T.basic_eq,even]
    change (1:Periodic k) • i.val = _
    exact one_smul _ _
  change forget (T.basic.repr (up k I (down k I i.val))) = _
  rw [p,← h,Module.Basis.repr_self,forget_single]

theorem encode_forget (x : Exterior k I) :
    T.encode (forget (T.basic.repr x)) = down k I x := by
  suffices e : T.encode.comp (forget.comp T.basic.repr.toLinearMap) = down k I from
    LinearMap.congr_fun e x
  apply T.basic.ext
  intro i
  change T.encode (forget (T.basic.repr (T.basic i))) = _
  rw [Module.Basis.repr_self,forget_single,T.encode_single,one_smul,T.basic_eq,even,down_smul]

def evaluation : Letters k T.S ≃ₗ[k] E₀ k I :=
  LinearEquiv.ofLinear T.encode T.decode (by
    apply LinearMap.ext
    intro x
    change T.encode (forget (T.basic.repr (up k I x))) = x
    rw [T.encode_forget,down_up]) (by
    apply Finsupp.lhom_ext
    intro i r
    rw [LinearMap.comp_apply,T.encode_single,map_smul,T.decode_word,
      Finsupp.smul_single,smul_eq_mul,mul_one,LinearMap.id_apply])

theorem evaluation_single (i : T.S) :
    T.evaluation (Finsupp.single i 1) = down k I i.val :=
  (T.encode_single i 1).trans (one_smul _ _)

theorem evaluation_times (i j : T.S) :
    T.evaluation (T.times i j) = down k I i.val * down k I j.val := by
  change T.encode (forget (T.basic.repr (i.val*j.val))) = _
  rw [T.encode_forget]
  exact map_mul (extChange (LaurentEvaluateOne.evalOne k).toRingHom I) _ _

theorem evaluation_unit : T.evaluation (Finsupp.single T.u 1) = 1 := by
  rw [T.evaluation_single]
  exact map_one (extChange (LaurentEvaluateOne.evalOne k).toRingHom I)

end Palette

#print axioms Palette.evaluation
#print axioms Palette.evaluation_times
#print axioms Palette.evaluation_unit
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
