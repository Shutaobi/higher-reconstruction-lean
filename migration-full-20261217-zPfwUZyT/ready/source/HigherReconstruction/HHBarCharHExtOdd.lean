import HigherReconstruction.HHBarCharHExtShift
import HigherReconstruction.HHBarCharHExtAxes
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

open Axis.Residual

def assemble (z : oddPiece k I n) : Clifford k I := Clifford.pair z.1.val z.2.val

theorem assembled {z : oddPiece k I n} : Clifford.weight n (assemble z) :=
  ⟨z.1.property,z.2.property⟩

theorem assembled_onto {x : Clifford k I} (h : Clifford.weight n x) :
    ∃ z : oddPiece k I n, assemble z=x :=
  ⟨(⟨x.fst,h.1⟩,⟨x.snd,h.2⟩),rfl⟩

theorem assembled_inj : Function.Injective (assemble (k:=k) (I:=I) (n:=n)) :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg Clifford.fst e))
    (Subtype.ext (congrArg Clifford.snd e))

theorem small_shift (x : ordinary k I) :
    small k I (uPow k I 1 • x) = period k 1 • small k I x := by
  rw [small,change_smul,uPow,origin_single,map_one]
  rfl

theorem small_flip (x : ordinary k I) :
    small k I (parity x) = parity (small k I x) := change_parity _ _

namespace Deep
variable (d : Deep b)
include d

set_option maxHeartbeats 1500000 in
theorem odd_mul_cls (x : Rows.Z b p) (y : Rows.Z b q) :
    assemble (d.odd (p+q) (cls (Square.complex b) (p+q)
      ((Square.algebra b).cycleMul (p:=p) (q:=q) rfl x y))) =
    assemble (d.odd p (cls (Square.complex b) p x)) *
    assemble (d.odd q (cls (Square.complex b) q y)) := by
  apply Clifford.ext
  · rw [Clifford.fst_mul,assemble,assemble,assemble,Clifford.fst_pair,
      Clifford.fst_pair,Clifford.fst_pair,Clifford.snd_pair,Clifford.snd_pair]
    apply show Function.Injective (reg k I) from faithful
    rw [map_add,map_smul,map_mul,map_mul,reg_sign,d.odd_fst,d.odd_fst,d.odd_fst,
      d.odd_snd,d.odd_snd]
    change small k I (x.val.1.val*y.val.1.val + uPow k I 1 •
      (x.val.2.val * parity y.val.2.val)) = _
    rw [map_add,small_shift,map_mul,map_mul,small_flip]
  · rw [Clifford.snd_mul,assemble,assemble,assemble,Clifford.snd_pair,
      Clifford.snd_pair,Clifford.snd_pair,Clifford.fst_pair,Clifford.fst_pair]
    apply show Function.Injective (reg k I) from faithful
    rw [map_add,map_mul,map_mul,reg_sign,d.odd_snd,d.odd_fst x,d.odd_snd y,
      d.odd_snd x,d.odd_fst y]
    change small k I (x.val.1.val*y.val.2.val + x.val.2.val*parity y.val.1.val) = _
    rw [map_add,map_mul,map_mul,small_flip]

theorem odd_mul (x : H (Square.complex b) p) (y : H (Square.complex b) q) :
    assemble (d.odd (p+q) ((Square.algebra b).classMul (p:=p) (q:=q) x y)) =
    assemble (d.odd p x) * assemble (d.odd q y) := by
  obtain ⟨x,rfl⟩ := (exacts (Square.complex b) p).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (Square.complex b) q).mkQ_surjective y
  exact (congrArg (fun u => assemble (d.odd (p+q) u))
    ((Square.algebra b).classMul_cls (p:=p) (q:=q) x y)).trans (d.odd_mul_cls x y)

theorem odd_one :
    assemble (d.odd 0 (cls (Square.complex b) 0 ⟨Square.one b,(Square.algebra b).du⟩)) = 1 := by
  apply Clifford.ext
  · rw [assemble,Clifford.fst_pair,Clifford.fst_one]
    apply show Function.Injective (reg k I) from faithful
    rw [d.odd_fst,map_one]
    exact map_one (small k I)
  · rw [assemble,Clifford.snd_pair,Clifford.snd_one]
    apply show Function.Injective (reg k I) from faithful
    rw [d.odd_snd,map_zero]
    exact map_zero (small k I)

#print axioms odd_mul
#print axioms odd_one
end Deep
end HExt
end HigherReconstruction.Characteristic.K
