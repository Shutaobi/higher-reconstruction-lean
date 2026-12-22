import HigherReconstruction.HHBarCharHyperPiece
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

open DiagonalPowerBoxes PointRecovery ExteriorCoordinates

/-- Bringing the finite index down to `Type 0` does not change any
summand; the homotopy witnessing the retraction is identically zero. -/
theorem of_split {p : Periodic (R k I)} {L K : Probe (R k I) p} [Fintype J]
    (P : J → Upper.Piece L K) (h : ∑ i, (P i).projector = Upper.idP L) :
    PointRecovery.Retracts L K := by
  classical
  let φ := (Fintype.equivFin J).symm
  let C := fun i => P (φ i)
  refine ⟨Fin (Fintype.card J),inferInstance,fun i=>(C i).n,fun i=>(C i).x,
    fun i=>(C i).y,fun i=>(C i).dx,fun i=>(C i).dy,0,?_⟩
  rw [map_zero,sub_eq_zero]
  exact (Equiv.sum_comp φ (fun j => (P j).projector)).trans h


namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

variable [Fintype J] (hb : Splits F b)

theorem model_ortho (d : Differential F) {V : Probe (R k I) (curvature F)}
    (P : (J → Bool) → Upper.Piece d.object V)
    (h : ∀ s, (P s).projector.val = B.project s) {s t : J → Bool} (e : s≠t) :
    Upper.op rfl (P s).x (P t).y = 0 := by
  apply Upper.Piece.orthogonal
  apply Subtype.ext
  exact (congrArg₂ (fun a b : ordinary k I => a*b) (h s) (h t)).trans (B.orthogonal e)

theorem model_sum [DecidableEq J] (d : Differential F) {V : Probe (R k I) (curvature F)}
    (P : (J → Bool) → Upper.Piece d.object V)
    (h : ∀ s, (P s).projector.val = B.project s) :
    ∑ s, (P s).projector = Upper.idP d.object := by
  apply Subtype.ext
  have hs := map_sum (homPart d.object.obj d.object.obj 0).subtype
        (fun s => (P s).projector) Finset.univ
  have q : ∑ s, ((P s).projector.val : ordinary k I) = ∑ s, B.project s :=
    Finset.sum_congr rfl (fun s _ => h s)
  exact hs.trans (q.trans B.total)

theorem piece_ortho {s t : J → Bool} (e : s≠t) :
    Upper.op rfl (B.piece hb s).x (B.piece hb t).y = 0 :=
  B.model_ortho (Differential.standard hb) (B.piece hb) (B.piece_proj hb) e

theorem piece_sum [DecidableEq J] :
    ∑ s : J → Bool, (B.piece hb s).projector = Upper.idP (point hb) :=
  B.model_sum (Differential.standard hb) (B.piece hb) (B.piece_proj hb)

set_option maxHeartbeats 1800000 in
theorem generated : PointRecovery.Retracts (k:=k) (I:=I) (p:=curvature F)
    (point hb) (B.primitive hb) := by
  classical
  exact of_split (J:=J → Bool) (k:=k) (I:=I) (p:=curvature F)
    (L:=point hb) (K:=B.primitive hb) (B.piece hb) (B.piece_sum hb)

variable [CharZero k] (M : Omission T b) (t : k)

theorem twisted_ortho {l r : J → Bool} (e : l≠r) :
    Upper.op rfl (B.twistedPiece hb M t l).x (B.twistedPiece hb M t r).y = 0 :=
  B.model_ortho (Differential.changed hb M t) (B.twistedPiece hb M t)
    (B.twistedPiece_proj hb M t) e

theorem twisted_sum [DecidableEq J] :
    ∑ s : J → Bool, (B.twistedPiece hb M t s).projector =
      Upper.idP (Differential.changed hb M t).object :=
  B.model_sum (Differential.changed hb M t) (B.twistedPiece hb M t)
    (B.twistedPiece_proj hb M t)

theorem generated_twist : PointRecovery.Retracts (Differential.changed hb M t).object
    (B.primitiveTwist hb M t) := by
  classical
  exact of_split _ (B.twisted_sum hb M t)

#print axioms piece_ortho
#print axioms generated
#print axioms twisted_ortho
#print axioms generated_twist
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
