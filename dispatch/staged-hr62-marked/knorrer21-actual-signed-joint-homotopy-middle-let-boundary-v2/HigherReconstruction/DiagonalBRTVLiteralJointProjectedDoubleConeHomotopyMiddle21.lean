import HigherReconstruction.DiagonalBRTVLiteralJointStalkProductSplitting21

/-! The first slot of the right pair in the original four-slot
homotopy balance. Pin the differential of the same stalk inl by
its typed Chain.commutation before additive normalization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain Cochain)

universe u
variable {R k I : Type u} [CommRing R] [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalJointProjectedDoubleConeHomotopy_middle21 (i : ℤ)
    (b : (object (s.entryCok T.down)).cochain.X (i+1))
    (a : (object (s.entryCok Q.down)).cochain.X (i+1+1))
    (e : (object (literalSuppliedJointCoh21 (s.entryCok T.down) J')).cochain.X (i+1+1)) :
    let A := object (s.entryCok Q.down)
    let B := object (s.entryCok T.down)
    let M := object (literalSuppliedJointCoh21 (s.entryCok T.down) J')
    let G : Chain A.cochain B.cochain :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
    let r : Chain A.cochain M.cochain :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down)
        (N:=literalSuppliedJointCoh21 (s.entryCok T.down) J') (Slice.topPushoutRelation21 top g)
    let j : Chain A.cochain (object J').cochain :=
      SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i
    let pB := literalJointCohStalkFirst21 (s.entryCok T.down) J'
    let bI := literalJointCohStalkHeadIn21 (s.entryCok T.down) J'
    let jI := literalJointCohStalkLastIn21 (s.entryCok T.down) J';
    -(M.cochain.d (i+1) (bI.app (i+1) b) + r.app (i+1+1) (-a)) +
        bI.app (i+1+1) (B.cochain.d (i+1) b + G.app (i+1+1) a + pB.app (i+1+1) e) =
        bI.app (i+1+1) (pB.app (i+1+1) e) + jI.app (i+1+1) (j.app (i+1+1) a) := by
  intro A B M G r j pB bI jI
  have hD : M.cochain.d (i+1) (bI.app (i+1) b) =
      bI.app (i+1+1) (B.cochain.d (i+1) b) := bI.comm (i+1) b
  have hR : r.app (i+1+1) a =
      -(bI.app (i+1+1) (G.app (i+1+1) a)) + jI.app (i+1+1) (j.app (i+1+1) a) :=
    literalJointCohStalkRelation_split21 s J' S' top g (i+1+1) a
  rw [hD]
  simp only [map_add, map_neg, hR]
  abel

#print axioms literalJointProjectedDoubleConeHomotopy_middle21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
