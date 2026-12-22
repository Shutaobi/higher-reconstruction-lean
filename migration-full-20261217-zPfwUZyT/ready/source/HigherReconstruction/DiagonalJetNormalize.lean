import HigherReconstruction.DiagonalJetMix
import HigherReconstruction.DiagonalJetLinearity

/-! # Simultaneous normalization of omitted coordinates and dual velocities -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T
open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts insert_symbol homotopy_exact)
variable [CharZero k] {x y : L k T} {r t : ℤ} {f : Co k (Index k T)}
namespace Chart
variable (C : Chart T b)
variable {J₀ : Type v} [DecidableEq J₀] {U : Finset J₀}
namespace System
variable {C : Chart T b} (R : C.System U)

def normalized (i : T) : (source C.ad).bar.HH (-1) := mix R.vm (fun j => R.z j.val) i

def velocity (i : T) : (source C.ad).bar.HH 0 := mix R.jm.transpose R.v i

theorem normalized_commute (i j : T) :
    (source C.ad).bar.bracket (-1) (-1) (R.normalized i) (R.normalized j) = 0 :=
  mix_zero R.vm (fun a => R.z a.val) (fun a => R.z a.val) ((source C.ad).bar.bider (-1) (-1))
    (fun a b => R.commute a.val b.val) i j

theorem normalized_all (i : T) (j : J₀) :
    (source C.ad).bar.bracket (-1) (-1) (R.normalized i) (R.z j) = 0 := by
  change (source C.ad).bar.bider (-1) (-1) (mix R.vm (fun a => R.z a.val) i) _ = _
  rw [mix,map_sum,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul,LinearMap.smul_apply,AlgebraBar.bider_apply,R.commute,smul_zero]

theorem normalized_dual (e : Fintype.card U = Fintype.card T) (i j : T) :
    (source C.ad).bar.bracket 0 (-1) (R.velocity i) (R.normalized j) =
      if i=j then strictOne C.ad else 0 := by
  apply mix_dual R.vm R.jm R.v (fun a => R.z a.val)
    ((source C.ad).bar.bider 0 (-1)) (strictOne C.ad) _ (R.square e) i j
  intro x y
  simp only [AlgebraBar.bider_apply,R.dual,Subtype.val_inj]

theorem normalized_jac (e : Fintype.card U = Fintype.card T) (i j : T) :
    C.J (R.normalized i) j = if j=i then 1 else 0 := by
  have h := congrArg (fun M : Matrix T T k => M j i) (R.square e)
  dsimp only at h
  rw [Matrix.mul_apply,Matrix.one_apply] at h
  rw [← C.jfun_val,normalized,mix,map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro a _
  rw [map_smul,smul_eq_mul,mul_comm,C.jfun_val]
  rfl

theorem normalized_order (i : T) : C.val (-1) (R.normalized i) ∈ Ef 2 :=
  C.order_sum 2 (fun a : U => R.z a.val) (fun a => R.vm a i) (fun a => R.vanish a.val)

theorem invert (j : U) : mix R.jm R.normalized j = R.z j.val := by
  change mix R.jm (mix R.vm (fun a => R.z a.val)) j = _
  rw [mix_comp,R.vj,mix_id]

#print axioms normalized_commute
#print axioms normalized_all
#print axioms normalized_dual
#print axioms normalized_jac
#print axioms normalized_order
#print axioms invert
end System
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
