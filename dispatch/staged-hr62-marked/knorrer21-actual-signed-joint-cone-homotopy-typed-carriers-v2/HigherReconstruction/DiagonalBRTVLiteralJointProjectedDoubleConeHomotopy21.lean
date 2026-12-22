import HigherReconstruction.DiagonalBRTVLiteralJointProjectedDoubleConeProject21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkProductSplitting21
import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy

/-! Actual retraction of the native Cone(U) to the same signed J'[1].
H on the four native coordinates has zero left pair and right
pair (inl b,-a). The homotopy is id-I P, before localizing. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open BoundedCoh.NativeHomotopy (NativeHomotopic)
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalJointProjectedDoubleConeHomotopyRow21 (i : ℤ) :
    (literalJointProjectedDoubleCone21 s J' S' top g).cochain.X (i+1) →ₗ[R]
      (literalJointProjectedDoubleCone21 s J' S' top g).cochain.X i := by
  let A := object (s.entryCok Q.down)
  let B := object (s.entryCok T.down)
  let M := object (literalSuppliedJointCoh21 (s.entryCok T.down) J')
  let L := B.cochain.X (i+1) × A.cochain.X (i+1+1)
  let K := M.cochain.X (i+1+1) × A.cochain.X (i+1+1+1)
  let b : L × K →ₗ[R] B.cochain.X (i+1) :=
    (LinearMap.fst R _ _).comp (LinearMap.fst R L K)
  let a : L × K →ₗ[R] A.cochain.X (i+1+1) :=
    (LinearMap.snd R _ _).comp (LinearMap.fst R L K)
  let bI := literalJointCohStalkHeadIn21 (s.entryCok T.down) J'
  exact (0 : L × K →ₗ[R] B.cochain.X i × A.cochain.X (i+1)).prod
    (((bI.app (i+1)).comp b).prod (-a))

theorem literalJointProjectedDoubleConeHomotopy_balance21 (i : ℤ)
    (b : (object (s.entryCok T.down)).cochain.X (i+1))
    (a : (object (s.entryCok Q.down)).cochain.X (i+1+1))
    (e : (object (literalSuppliedJointCoh21 (s.entryCok T.down) J')).cochain.X (i+1+1))
    (c : (object (s.entryCok Q.down)).cochain.X (i+1+1+1)) :
    (literalJointProjectedDoubleCone21 s J' S' top g).cochain.d i
      (literalJointProjectedDoubleConeHomotopyRow21 s J' S' top g i ((b,a),(e,c))) +
    literalJointProjectedDoubleConeHomotopyRow21 s J' S' top g (i+1)
      ((literalJointProjectedDoubleCone21 s J' S' top g).cochain.d (i+1) ((b,a),(e,c))) =
    ((b,a),((literalJointCohStalkHeadIn21 (s.entryCok T.down) J').app (i+1+1)
      ((literalJointCohStalkFirst21 (s.entryCok T.down) J').app (i+1+1) e) +
      (literalJointCohStalkLastIn21 (s.entryCok T.down) J').app (i+1+1)
        ((SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i).app (i+1+1) a),c)) := by
  let A := object (s.entryCok Q.down)
  let B := object (s.entryCok T.down)
  let M := object (literalSuppliedJointCoh21 (s.entryCok T.down) J')
  let C := literalJointProjectedDoubleCone21 s J' S' top g
  let G : Chain A.cochain B.cochain :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let r : Chain A.cochain M.cochain :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down)
      (N:=literalSuppliedJointCoh21 (s.entryCok T.down) J') (Slice.topPushoutRelation21 top g)
  let j : Chain A.cochain (object J').cochain :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i
  let pB := literalJointCohStalkFirst21 (s.entryCok T.down) J'
  let bI := literalJointCohStalkHeadIn21 (s.entryCok T.down) J'
  let jI := literalJointCohStalkLastIn21 (s.entryCok T.down) J'
  change C.cochain.d i ((0,0),(bI.app (i+1) b,-a)) +
    literalJointProjectedDoubleConeHomotopyRow21 s J' S' top g (i+1)
      (C.cochain.d (i+1) ((b,a),(e,c))) = _
  rw [literalJointProjectedDoubleCone_d21 s J' S' top g i 0 0 (bI.app (i+1) b) (-a),
    literalJointProjectedDoubleCone_d21 s J' S' top g (i+1) b a e c]
  apply Prod.ext
  · apply Prod.ext
    · change (B.cochain.d i 0 + G.app (i+1) 0 + pB.app (i+1) (bI.app (i+1) b)) + 0 = b
      have hb : pB.app (i+1) (bI.app (i+1) b) = b :=
        literalJointCohStalkFirst_headIn21 (s.entryCok T.down) J' (i+1) b
      simp only [map_zero, zero_add, add_zero, hb]
    · change (-A.cochain.d (i+1) 0 - (-a)) + 0 = a
      simp only [map_zero, neg_zero, zero_sub, neg_neg, add_zero]
  · apply Prod.ext
    · change -(M.cochain.d (i+1) (bI.app (i+1) b) + r.app (i+1+1) (-a)) +
        bI.app (i+1+1) (B.cochain.d (i+1) b + G.app (i+1+1) a + pB.app (i+1+1) e) =
        bI.app (i+1+1) (pB.app (i+1+1) e) + jI.app (i+1+1) (j.app (i+1+1) a)
      have hR : r.app (i+1+1) a =
          -(bI.app (i+1+1) (G.app (i+1+1) a)) + jI.app (i+1+1) (j.app (i+1+1) a) :=
        literalJointCohStalkRelation_split21 s J' S' top g (i+1+1) a
      simp only [map_add, map_neg, bI.comm (i+1) b, hR]
      abel
    · change A.cochain.d (i+1+1) (-a) + -(-A.cochain.d (i+1+1) a - c) = c
      rw [map_neg]
      abel

theorem literalJointProjectedDoubleCone_contract21 :
    NativeHomotopic (A:=literalJointProjectedDoubleCone21 s J' S' top g)
      (B:=literalJointProjectedDoubleCone21 s J' S' top g)
      (𝟙 (literalJointProjectedDoubleCone21 s J' S' top g))
      (literalJointProjectedDoubleConeProject21 s J' S' top g ≫
        literalJointProjectedDoubleConeInclude21 s J' S' top g) := by
  refine ⟨literalJointProjectedDoubleConeHomotopyRow21 s J' S' top g, ?_⟩
  intro i x
  rcases x with ⟨⟨b,a⟩,⟨e,c⟩⟩
  let C := literalJointProjectedDoubleCone21 s J' S' top g
  let pB := literalJointCohStalkFirst21 (s.entryCok T.down) J'
  let pJ := literalJointCohStalkSecond21 (s.entryCok T.down) J'
  let bI := literalJointCohStalkHeadIn21 (s.entryCok T.down) J'
  let jI := literalJointCohStalkLastIn21 (s.entryCok T.down) J'
  let A := object (s.entryCok Q.down)
  let j : Chain A.cochain (object J').cochain :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i
  change (((b,a),(e,c)) : C.cochain.X (i+1)) -
    (((0,0),(jI.app (i+1+1) (pJ.app (i+1+1) e - j.app (i+1+1) a),0)) :
      C.cochain.X (i+1)) =
    C.cochain.d i (literalJointProjectedDoubleConeHomotopyRow21 s J' S' top g i ((b,a),(e,c))) +
    literalJointProjectedDoubleConeHomotopyRow21 s J' S' top g (i+1)
      (C.cochain.d (i+1) ((b,a),(e,c)))
  rw [literalJointProjectedDoubleConeHomotopy_balance21 s J' S' top g i b a e c]
  apply Prod.ext
  · apply Prod.ext
    · exact sub_zero b
    · exact sub_zero a
  · apply Prod.ext
    · change e - jI.app (i+1+1) (pJ.app (i+1+1) e - j.app (i+1+1) a) =
        bI.app (i+1+1) (pB.app (i+1+1) e) + jI.app (i+1+1) (j.app (i+1+1) a)
      have hSp : bI.app (i+1+1) (pB.app (i+1+1) e) +
          jI.app (i+1+1) (pJ.app (i+1+1) e) = e :=
        literalJointCohStalk_coordinates21 (s.entryCok T.down) J' (i+1+1) e
      calc
        _ = (bI.app (i+1+1) (pB.app (i+1+1) e) +
            jI.app (i+1+1) (pJ.app (i+1+1) e)) -
            jI.app (i+1+1) (pJ.app (i+1+1) e - j.app (i+1+1) a) :=
          congrArg (fun y => y - jI.app (i+1+1) (pJ.app (i+1+1) e - j.app (i+1+1) a)) hSp.symm
        _ = _ := by rw [map_sub]; abel
    · exact sub_zero c

private theorem literalJointProjectedChain_ext21 {X Y : Cochain.{u,u} R} {f g : Chain X Y}
    (e : ∀ i x, f.app i x = g.app i x) : f = g := by
  have he : f.app = g.app := funext (fun i => LinearMap.ext (e i))
  cases f
  cases g
  cases he
  rfl

theorem literalJointProjectedDoubleCone_include_project21 :
    literalJointProjectedDoubleConeInclude21 s J' S' top g ≫
      literalJointProjectedDoubleConeProject21 s J' S' top g = 𝟙 (nativeShift31 (object J') 1) := by
  let C := literalJointProjectedDoubleCone21 s J' S' top g
  let J := object J'
  change Chain.comp
    (show Chain C.cochain (nativeShift31 J 1).cochain from
      literalJointProjectedDoubleConeProject21 s J' S' top g)
    (show Chain (nativeShift31 J 1).cochain C.cochain from
      literalJointProjectedDoubleConeInclude21 s J' S' top g) =
    Chain.id (nativeShift31 J 1).cochain
  apply literalJointProjectedChain_ext21
  intro i z
  let p := literalJointCohStalkSecond21 (s.entryCok T.down) J'
  let q := literalJointCohStalkLastIn21 (s.entryCok T.down) J'
  let A := object (s.entryCok Q.down)
  let j : Chain A.cochain (object J').cochain :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i
  change p.app (i+1) (q.app (i+1) z) - j.app (i+1) 0 = z
  have hJ : p.app (i+1) (q.app (i+1) z) = z :=
    literalJointCohStalkSecond_lastIn21 (s.entryCok T.down) J' (i+1) z
  rw [hJ, map_zero, sub_zero]

#print axioms literalJointProjectedDoubleConeHomotopyRow21
#print axioms literalJointProjectedDoubleConeHomotopy_balance21
#print axioms literalJointProjectedDoubleCone_contract21
#print axioms literalJointProjectedDoubleCone_include_project21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
