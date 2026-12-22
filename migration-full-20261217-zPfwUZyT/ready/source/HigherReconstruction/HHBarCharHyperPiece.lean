import HigherReconstruction.HHBarCharHyperSpan
import HigherReconstruction.HHBarCharHyperConnect
import HigherReconstruction.HHBarCharUpperPiece
import HigherReconstruction.HHBarCharHyperTotal
import HigherReconstruction.DiagonalTargetSplit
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

namespace Blocks
variable {y w : J → I} (B : Blocks T b y w)

variable [Fintype J] (hb : Splits F b)

/-- The two opposite arrows in a homogeneous equivalence of idempotents
can be read as a split pair to and from the fixed finite image probe.
The statement is uniform in the twist of the ambient differential. -/
theorem by_model (d : Differential F) (V : Probe (R k I) (curvature F))
    (S : Upper.Retract V d.object) (eS : S.proj.val = B.p₀)
    (h : ∀ {n : ℤ} {x : ordinary k I}, x ∈ good k T n →
      delta (D b) x=0 → delta d.op x=0) (s : J → Bool) :
    ∃ P : Upper.Piece d.object V, P.projector.val = B.project s := by
  obtain ⟨n,m,x,z,nm,gx,gz,dx,dz,xz,zx,px,_⟩ := B.connect (fun _ => true) s
  obtain rfl : m = -n := by omega
  let a : Upper.Ar d.object d.object n := ⟨x,degree_on_vectors _ _ gx.1⟩
  let c : Upper.Ar d.object d.object (-n) := ⟨z,degree_on_vectors _ _ gz.1⟩
  have da : (Upper.H d.object d.object).d n a = 0 :=
    Subtype.ext ((d.graded_d (b:=b) n ⟨x,gx.1⟩).trans (h gx dx))
  have dc : (Upper.H d.object d.object).d (-n) c = 0 :=
    Subtype.ext ((d.graded_d (b:=b) (-n) ⟨z,gz.1⟩).trans (h gz dz))
  have e : Upper.op (add_neg_cancel n) a c = S.proj :=
    Subtype.ext (xz.trans eS.symm)
  have l : Upper.op (zero_add n) S.proj a = a := by
    apply Subtype.ext
    exact (congrArg (fun a : ordinary k I => a * x) eS).trans px
  refine ⟨Upper.Piece.move S a c da dc e,?_⟩
  rw [Upper.Piece.move_proj S a c da dc e l]
  exact zx

def piece (s : J → Bool) : Upper.Piece (point hb) (B.primitive hb) :=
  (B.by_model (Differential.standard hb) _ (B.ordinarySplit hb) (B.ordinary_proj hb)
    (fun _ hx => hx) s).choose

theorem piece_proj (s : J → Bool) :
    (B.piece hb s).projector.val = B.project s :=
  (B.by_model (Differential.standard hb) _ (B.ordinarySplit hb) (B.ordinary_proj hb)
    (fun _ hx => hx) s).choose_spec

def twistedPiece [CharZero k] (M : Omission T b) (t : k) (s : J → Bool) :
    Upper.Piece (Differential.changed hb M t).object (B.primitiveTwist hb M t) :=
  (B.by_model (Differential.changed hb M t) _ (B.twistedSplit hb M t)
    (B.twisted_proj hb M t) (fun gx hx => (M.untwisted t gx).trans hx) s).choose

theorem twistedPiece_proj [CharZero k] (M : Omission T b) (t : k) (s : J → Bool) :
    (B.twistedPiece hb M t s).projector.val = B.project s :=
  (B.by_model (Differential.changed hb M t) _ (B.twistedSplit hb M t)
    (B.twisted_proj hb M t) (fun gx hx => (M.untwisted t gx).trans hx) s).choose_spec

#print axioms piece_proj
#print axioms twistedPiece_proj
end Blocks


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
