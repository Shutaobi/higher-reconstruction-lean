import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeCompare21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkSecondRelation21

/-! The second exact leg out of the same joint relation cone.
On native slots it is (π_J,+id), so its shifted source component
has the opposite sign to the left comparison (π_B,−id).
This is a raw statement before either localization or any triangle claim. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalJointStalkConeRightCompare21 :
    literalJointRelationStalkCone21 s J' S' top g ⟶
      ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i := by
  let A := s.entryCok Q.down
  let B := s.entryCok T.down
  let M := literalSuppliedJointCoh21 B J'
  let j : Chain (object A).cochain (object J').cochain :=
    SYStalk.StalkComplex.morphism (M:=A) (N:=J') top.i
  let r : Chain (object A).cochain (object M).cochain :=
    SYStalk.StalkComplex.morphism (M:=A) (N:=M) (Slice.topPushoutRelation21 top g)
  let q : Chain (object M).cochain (object J').cochain :=
    literalJointCohStalkSecond21 B J'
  exact (show Chain (literalJointRelationStalkCone21 s J' S' top g).cochain
      (ordinaryStalkCone31 (M:=A) (N:=J') top.i).cochain from {
    app i := ((q.app i).comp
      (LinearMap.fst R ((object M).cochain.X i) ((object A).cochain.X (i+1)))).prod
      (LinearMap.snd R ((object M).cochain.X i) ((object A).cochain.X (i+1)))
    comm i := by
      rintro ⟨e,x⟩
      change ((object J').cochain.d i (q.app i e) + j.app (i+1) x,
        -(object A).cochain.d (i+1) x) =
        (q.app (i+1) ((object M).cochain.d i e + r.app (i+1) x),
          -(object A).cochain.d (i+1) x)
      apply Prod.ext
      · change (object J').cochain.d i (q.app i e) + j.app (i+1) x =
          q.app (i+1) ((object M).cochain.d i e + r.app (i+1) x)
        have hq : (object J').cochain.d i (q.app i e) =
            q.app (i+1) ((object M).cochain.d i e) := q.comm i e
        have hj : q.app (i+1) (r.app (i+1) x) = j.app (i+1) x :=
          literalJointCohStalkSecond_relation21 s J' S' top g (i+1) x
        calc
          _ = q.app (i+1) ((object M).cochain.d i e) + q.app (i+1) (r.app (i+1) x) :=
            congrArg₂ (fun y z : (object J').cochain.X (i+1) => y + z) hq hj.symm
          _ = _ := (map_add (q.app (i+1)) _ _).symm
      · rfl })

theorem literalJointStalkConeRightCompare_app21 (i : ℤ)
    (e : (object (literalSuppliedJointCoh21 (s.entryCok T.down) J')).cochain.X i)
    (x : (object (s.entryCok Q.down)).cochain.X (i+1)) :
    (show Chain (literalJointRelationStalkCone21 s J' S' top g).cochain
      (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i).cochain from
        literalJointStalkConeRightCompare21 s J' S' top g).app i (e,x) =
      ((literalJointCohStalkSecond21 (s.entryCok T.down) J').app i e,x) := rfl

theorem literalJointStalkCone_compare_sourceSigns21 (i : ℤ)
    (e : (object (literalSuppliedJointCoh21 (s.entryCok T.down) J')).cochain.X i)
    (x : (object (s.entryCok Q.down)).cochain.X (i+1)) :
    let lAt : (object (s.entryCok T.down)).cochain.X i ×
        (object (s.entryCok Q.down)).cochain.X (i+1) :=
      (show Chain (literalJointRelationStalkCone21 s J' S' top g).cochain
        (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g).cochain from
          literalJointStalkConeCompare21 s J' S' top g).app i (e,x)
    let rAt : (object J').cochain.X i × (object (s.entryCok Q.down)).cochain.X (i+1) :=
      (show Chain (literalJointRelationStalkCone21 s J' S' top g).cochain
        (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=J') top.i).cochain from
          literalJointStalkConeRightCompare21 s J' S' top g).app i (e,x)
    lAt.2 = -rAt.2 := rfl

#print axioms literalJointStalkConeRightCompare21
#print axioms literalJointStalkConeRightCompare_app21
#print axioms literalJointStalkCone_compare_sourceSigns21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
