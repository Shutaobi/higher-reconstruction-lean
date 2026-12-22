import HigherReconstruction.HHBarCharUpperPiece
import HigherReconstruction.HHBarCharUpperEquiv

/-! Regrade a genuine graded split into a strict degree-zero retract.
This low-cost leaf works on abstract probes; it never unfolds a
specific hyperbolic idempotent or Fold model. -/

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u
namespace Characteristic.Upper.Piece
variable {A : Type u} [CommRing A] {p : Periodic A} {U V : Probe A p}

def shiftRetract31 (T : Piece U V) : Retract (V.shift T.n) U where
  inn := away (add_neg_cancel T.n) T.y
  out := toward T.x
  di := away_d (add_neg_cancel T.n) T.y T.dy
  do' := toward_d T.x T.dx
  back := by
    apply Subtype.ext
    exact congrArg (fun x : Ar V V 0 => x.val) T.back

theorem shiftRetract_projectorVal31 (T : Piece U V) :
    T.shiftRetract31.proj.val = T.projector.val := rfl

#print axioms shiftRetract31
#print axioms shiftRetract_projectorVal31
end Characteristic.Upper.Piece
end HigherReconstruction
end
