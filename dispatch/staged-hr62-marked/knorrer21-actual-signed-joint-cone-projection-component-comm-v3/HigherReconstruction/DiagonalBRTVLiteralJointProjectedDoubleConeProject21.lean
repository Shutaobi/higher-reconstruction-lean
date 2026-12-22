import HigherReconstruction.DiagonalBRTVLiteralJointProjectedDoubleConeRows21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkSecondRelation21
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! The genuine chain projection P on Cone(U) goes to the actual
signed J'[1]. Its right slot is π_J(e)-j'(a), for the same original
joint relation and comparison. This does not assert a retraction. -/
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

def literalJointProjectedDoubleConeProjectRow21 (i : ℤ) :
    (literalJointProjectedDoubleCone21 s J' S' top g).cochain.X i →ₗ[R]
      (object J').cochain.X (i+1) := by
  let A := object (s.entryCok Q.down)
  let B := object (s.entryCok T.down)
  let M := object (literalSuppliedJointCoh21 (s.entryCok T.down) J')
  let L := B.cochain.X i × A.cochain.X (i+1)
  let K := M.cochain.X (i+1) × A.cochain.X (i+1+1)
  let e : L × K →ₗ[R] M.cochain.X (i+1) :=
    (LinearMap.fst R _ _).comp (LinearMap.snd R L K)
  let a : L × K →ₗ[R] A.cochain.X (i+1) :=
    (LinearMap.snd R _ _).comp (LinearMap.fst R L K)
  let p := literalJointCohStalkSecond21 (s.entryCok T.down) J'
  let j : Chain A.cochain (object J').cochain :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i
  exact (p.app (i+1)).comp e - (j.app (i+1)).comp a

def literalJointProjectedDoubleConeProject21 :
    literalJointProjectedDoubleCone21 s J' S' top g ⟶ nativeShift31 (object J') 1 := by
  let A := object (s.entryCok Q.down)
  let M := object (literalSuppliedJointCoh21 (s.entryCok T.down) J')
  let J := object J'
  let p : Chain M.cochain J.cochain := literalJointCohStalkSecond21 (s.entryCok T.down) J'
  let j : Chain A.cochain J.cochain :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i
  let r : Chain A.cochain M.cochain := SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down)
    (N:=literalSuppliedJointCoh21 (s.entryCok T.down) J') (Slice.topPushoutRelation21 top g)
  exact (show Chain (literalJointProjectedDoubleCone21 s J' S' top g).cochain
      (nativeShift31 J 1).cochain from {
    app i := literalJointProjectedDoubleConeProjectRow21 s J' S' top g i
    comm i := by
      rintro ⟨⟨b,a⟩,⟨e,c⟩⟩
      change (nativeShift31 J 1).cochain.d i (p.app (i+1) e - j.app (i+1) a) =
        literalJointProjectedDoubleConeProjectRow21 s J' S' top g (i+1)
          ((literalJointProjectedDoubleCone21 s J' S' top g).cochain.d i ((b,a),(e,c)))
      rw [actualNativeShiftOneSigned_d31,
        literalJointProjectedDoubleCone_d21 s J' S' top g i b a e c]
      change -(J.cochain.d (i+1) (p.app (i+1) e - j.app (i+1) a)) =
        p.app (i+1+1) (-(M.cochain.d (i+1) e + r.app (i+1+1) c)) -
          j.app (i+1+1) (-A.cochain.d (i+1) a - c)
      have hrc : p.app (i+1+1) (r.app (i+1+1) c) = j.app (i+1+1) c :=
        literalJointCohStalkSecond_relation21 s J' S' top g (i+1+1) c
      have hp : J.cochain.d (i+1) (p.app (i+1) e) =
          p.app (i+1+1) (M.cochain.d (i+1) e) := p.comm (i+1) e
      have hj : J.cochain.d (i+1) (j.app (i+1) a) =
          j.app (i+1+1) (A.cochain.d (i+1) a) := j.comm (i+1) a
      let u : J.cochain.X (i+1+1) := p.app (i+1+1) (M.cochain.d (i+1) e)
      let v : J.cochain.X (i+1+1) := j.app (i+1+1) (A.cochain.d (i+1) a)
      let w : J.cochain.X (i+1+1) := j.app (i+1+1) c
      have hd : J.cochain.d (i+1) (p.app (i+1) e - j.app (i+1) a) = u - v := by
        calc
          _ = J.cochain.d (i+1) (p.app (i+1) e) -
              J.cochain.d (i+1) (j.app (i+1) a) := map_sub _ _ _
          _ = _ := congrArg₂ (fun x y : J.cochain.X (i+1+1) => x - y) hp hj
      have he : p.app (i+1+1) (-(M.cochain.d (i+1) e + r.app (i+1+1) c)) =
          -(u + w) := by
        change _ = -(p.app (i+1+1) (M.cochain.d (i+1) e) + j.app (i+1+1) c)
        rw [map_neg, map_add, hrc]
      have ha : j.app (i+1+1) (-A.cochain.d (i+1) a - c) = -v - w := by
        change _ = -(j.app (i+1+1) (A.cochain.d (i+1) a)) - j.app (i+1+1) c
        rw [map_sub, map_neg]
      have hsign (x y z : J.cochain.X (i+1+1)) :
          -(x - y) = -(x + z) - (-y - z) := by abel
      calc
        _ = -(u - v) := congrArg (fun x : J.cochain.X (i+1+1) => -x) hd
        _ = -(u + w) - (-v - w) := hsign u v w
        _ = _ := congrArg₂ (fun x y : J.cochain.X (i+1+1) => x - y) he.symm ha.symm })

#print axioms literalJointProjectedDoubleConeProjectRow21
#print axioms literalJointProjectedDoubleConeProject21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
