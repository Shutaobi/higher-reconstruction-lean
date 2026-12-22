import HigherReconstruction.DiagonalBRTVLiteralSuppliedJointStalkConeToW21

/-! The unchanged J' coordinate of the actual signed joint
relation r=(-g,j'). Its native stalk projection reads exactly
the original top inclusion, not a substitute projective stalk. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open SYStalk.StalkBounded
open DiagonalTower (Chain)

universe u
variable {R : Type u} [CommRing R]

def literalJointCohStalkSecond21 (B J : Coh R) :
    Chain (object (literalSuppliedJointCoh21 B J)).cochain (object J).cochain :=
  SYStalk.StalkComplex.morphism (M:=literalSuppliedJointCoh21 B J) (N:=J)
    (LinearMap.snd R B.M J.M)

variable {k I : Type u} [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalJointCohStalkSecond_relation21 (i : ℤ)
    (x : (object (s.entryCok Q.down)).cochain.X i) :
    (literalJointCohStalkSecond21 (s.entryCok T.down) J').app i
      ((SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down)
        (N:=literalSuppliedJointCoh21 (s.entryCok T.down) J') (Slice.topPushoutRelation21 top g)).app i x)
    = (SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i).app i x := by
  by_cases hi : i = 0
  · subst i
    rfl
  · letI : Subsingleton ((object J').cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial J' i hi
    exact Subsingleton.elim _ _

#print axioms literalJointCohStalkSecond21
#print axioms literalJointCohStalkSecond_relation21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
