import HigherReconstruction.HHBarCharCentral
import HigherReconstruction.DiagonalActionProduct

/-! Images of individual degrees of the genuine characteristic map,
represented by reduced closed operators. No choice of a vector-space
section of the cohomology quotient occurs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

variable (hb : Splits F b) (W : Resolution (diagonalModule hb)) {m : ℤ}
  {X Y : End k I}


def Hit (n : ℤ) (X : End k I) : Prop :=
  ∃ (u : HH hb W n) (x : cycles (ordinaryK b) n),
    characteristic hb W n u = cls (ordinaryK b) n x ∧ small k I x.val.val = X

namespace Hit
variable {hb W}

omit [DecidableEq I] in
theorem zero : Hit hb W n 0 :=
  ⟨0,0,by rw [map_zero,map_zero],map_zero _⟩

omit [DecidableEq I] in
theorem homogeneous (h : Hit hb W n X) : wt n X := by
  obtain ⟨_,x,_,rfl⟩ := h
  exact small_wt x.val.property

omit [DecidableEq I] in
theorem add (h : Hit hb W n X) (g : Hit hb W n Y) : Hit hb W n (X+Y) := by
  obtain ⟨u,x,hx,rfl⟩ := h
  obtain ⟨v,y,hy,rfl⟩ := g
  refine ⟨u+v,x+y,?_,?_⟩
  · rw [map_add,hx,hy,map_add]
  · exact map_add (small k I) x.val.val y.val.val

omit [DecidableEq I] in
theorem mul (h : Hit hb W n X) (g : Hit hb W m Y) : Hit hb W (n+m) (X*Y) := by
  obtain ⟨u,x,hx,rfl⟩ := h
  obtain ⟨v,y,hy,rfl⟩ := g
  refine ⟨mult u v,cmul b (n:=n) (m:=m) x y,?_,?_⟩
  · rw [characteristic_mul,hx,hy,hmul_cls]
  · exact map_mul (small k I) x.val.val y.val.val

theorem lift (h : Hit hb W n X) (x : cycles (ordinaryK b) n)
    (hx : small k I x.val.val = X) :
    ∃ u, characteristic hb W n u = cls (ordinaryK b) n x := by
  obtain ⟨u,y,hy,ey⟩ := h
  exact ⟨u,hy.trans (class_at_origin y x (ey.trans hx.symm))⟩

end Hit
#print axioms Hit.mul
#print axioms Hit.lift
end HigherReconstruction.Characteristic.K
