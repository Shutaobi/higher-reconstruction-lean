import HigherReconstruction.DiagonalBRTVLiteralJointStalkConeCompare21
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The two signed rows of the literal cone of the original
(pr_B,-id) comparison, at the four actual coordinates. No
replacement complex or claim of perfectness is used here. -/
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

abbrev literalJointProjectedDoubleCone21 : BoundedCoh R :=
  chainCone31 (literalJointStalkConeCompare21 s J' S' top g)

theorem literalJointProjectedDoubleCone_d21 (i : ℤ)
    (b : (object (s.entryCok T.down)).cochain.X i)
    (a : (object (s.entryCok Q.down)).cochain.X (i+1))
    (e : (object (literalSuppliedJointCoh21 (s.entryCok T.down) J')).cochain.X (i+1))
    (c : (object (s.entryCok Q.down)).cochain.X (i+1+1)) :
    (literalJointProjectedDoubleCone21 s J' S' top g).cochain.d i ((b,a),(e,c)) =
      (((object (s.entryCok T.down)).cochain.d i b +
          (@id ((object (s.entryCok T.down)).cochain.X (i+1))
            ((SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g).app (i+1) a)) +
          (literalJointCohStalkFirst21 (s.entryCok T.down) J').app (i+1) e,
        -((object (s.entryCok Q.down)).cochain.d (i+1) a) - c),
      (-((object (literalSuppliedJointCoh21 (s.entryCok T.down) J')).cochain.d (i+1) e +
          (@id ((object (literalSuppliedJointCoh21 (s.entryCok T.down) J')).cochain.X (i+1+1))
            ((SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down)
              (N:=literalSuppliedJointCoh21 (s.entryCok T.down) J') (Slice.topPushoutRelation21 top g)).app
                (i+1+1) c))),
        (object (s.entryCok Q.down)).cochain.d (i+1+1) c)) := by
  let A := object (s.entryCok Q.down)
  let B := object (s.entryCok T.down)
  let M := object (literalSuppliedJointCoh21 (s.entryCok T.down) J')
  let G : Chain A.cochain B.cochain :=
    SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g
  let Rj : Chain A.cochain M.cochain := SYStalk.StalkComplex.morphism
    (M:=s.entryCok Q.down) (N:=literalSuppliedJointCoh21 (s.entryCok T.down) J')
    (Slice.topPushoutRelation21 top g)
  let P := literalJointCohStalkFirst21 (s.entryCok T.down) J'
  let U : Chain (literalJointRelationStalkCone21 s J' S' top g).cochain
      (ordinaryStalkCone31 (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g).cochain :=
    literalJointStalkConeCompare21 s J' S' top g
  let uAt : B.cochain.X (i+1) × A.cochain.X (i+1+1) := U.app (i+1) (e,c)
  have hU : uAt = (P.app (i+1) e,-c) :=
    literalJointStalkConeCompare_app21 s J' S' top g (i+1) e c
  change ((B.cochain.d i b + G.app (i+1) a, -A.cochain.d (i+1) a) + uAt,
    -((M.cochain.d (i+1) e + Rj.app (i+1+1) c), -A.cochain.d (i+1+1) c)) = _
  rw [hU]
  change (((B.cochain.d i b + G.app (i+1) a) + P.app (i+1) e,
     -A.cochain.d (i+1) a + -c),
    (-(M.cochain.d (i+1) e + Rj.app (i+1+1) c), -(-A.cochain.d (i+1+1) c))) =
      (((B.cochain.d i b + G.app (i+1) a) + P.app (i+1) e, -A.cochain.d (i+1) a - c),
      (-(M.cochain.d (i+1) e + Rj.app (i+1+1) c), A.cochain.d (i+1+1) c))
  rw [sub_eq_add_neg, neg_neg]

#print axioms literalJointProjectedDoubleCone21
#print axioms literalJointProjectedDoubleCone_d21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
