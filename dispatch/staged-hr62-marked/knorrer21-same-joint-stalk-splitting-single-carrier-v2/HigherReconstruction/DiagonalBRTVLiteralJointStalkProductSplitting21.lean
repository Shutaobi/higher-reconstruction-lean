import HigherReconstruction.DiagonalBRTVLiteralJointProjectedDoubleConeInclude21

/-! The concrete product coordinates needed by the homotopy on the
same joint cone: inl, first projection, the two-part identity, and
the actual signed relation (-g,j') on that product. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain)

universe u
variable {R : Type u} [CommRing R]

def literalJointCohStalkHeadIn21 (B J : Coh R) :
    Chain (object B).cochain (object (literalSuppliedJointCoh21 B J)).cochain :=
  SYStalk.StalkComplex.morphism (M:=B) (N:=literalSuppliedJointCoh21 B J)
    (LinearMap.inl R B.M J.M)

theorem literalJointCohStalkFirst_headIn21 (B J : Coh R) (i : ℤ) (z : (object B).cochain.X i) :
    (literalJointCohStalkFirst21 B J).app i ((literalJointCohStalkHeadIn21 B J).app i z) = z := by
  by_cases hi : i = 0
  · subst i
    rfl
  · letI : Subsingleton ((object B).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial B i hi
    exact Subsingleton.elim _ _

theorem literalJointCohStalk_coordinates21 (B J : Coh R) (i : ℤ)
    (e : (object (literalSuppliedJointCoh21 B J)).cochain.X i) :
    (literalJointCohStalkHeadIn21 B J).app i ((literalJointCohStalkFirst21 B J).app i e) +
      (literalJointCohStalkLastIn21 B J).app i ((literalJointCohStalkSecond21 B J).app i e) = e := by
  by_cases hi : i = 0
  · subst i
    change (e.1, (0 : J.M)) + ((0 : B.M), e.2) = e
    exact Prod.ext (add_zero _) (zero_add _)
  · letI : Subsingleton ((object (literalSuppliedJointCoh21 B J)).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial (literalSuppliedJointCoh21 B J) i hi
    exact Subsingleton.elim _ _

variable {k I : Type u} [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalJointCohStalkRelation_split21 (i : ℤ)
    (a : (object (s.entryCok Q.down)).cochain.X i) :
    (SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down)
      (N:=literalSuppliedJointCoh21 (s.entryCok T.down) J') (Slice.topPushoutRelation21 top g)).app i a =
    -((literalJointCohStalkHeadIn21 (s.entryCok T.down) J').app i
      ((SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=s.entryCok T.down) g).app i a)) +
    (literalJointCohStalkLastIn21 (s.entryCok T.down) J').app i
      ((SYStalk.StalkComplex.morphism (M:=s.entryCok Q.down) (N:=J') top.i).app i a) := by
  by_cases hi : i = 0
  · subst i
    change (-g a, top.i a) =
      -(g a, (0 : J'.M)) + ((0 : (s.entryCok T.down).M), top.i a)
    apply Prod.ext
    · exact (add_zero (-g a)).symm
    · change top.i a = -(0 : J'.M) + top.i a
      rw [neg_zero, zero_add]
  · exact @Subsingleton.elim
      ((SYStalk.StalkComplex.single (literalSuppliedJointCoh21 (s.entryCok T.down) J')).X i)
      (SYStalk.StalkComplex.nonzero_degree_trivial (literalSuppliedJointCoh21 (s.entryCok T.down) J') i hi)
      _ _

#print axioms literalJointCohStalkHeadIn21
#print axioms literalJointCohStalkFirst_headIn21
#print axioms literalJointCohStalk_coordinates21
#print axioms literalJointCohStalkRelation_split21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
