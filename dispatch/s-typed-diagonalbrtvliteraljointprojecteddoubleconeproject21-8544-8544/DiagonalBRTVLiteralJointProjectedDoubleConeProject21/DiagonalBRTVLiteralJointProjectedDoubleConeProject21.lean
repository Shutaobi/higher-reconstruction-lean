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
  let p := literalJointCohStalkSecond21 (s.entryCok T.down) J'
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
      simp only [map_sub, map_add, map_neg, p.comm (i+1) e, j.comm (i+1) a, hrc]
      abel })

#print axioms literalJointProjectedDoubleConeProjectRow21
#print axioms literalJointProjectedDoubleConeProject21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
