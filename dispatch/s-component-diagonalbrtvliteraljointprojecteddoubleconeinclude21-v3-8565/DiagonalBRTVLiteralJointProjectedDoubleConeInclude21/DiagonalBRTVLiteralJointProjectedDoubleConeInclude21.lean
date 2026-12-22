import HigherReconstruction.DiagonalBRTVLiteralJointProjectedDoubleConeRows21
import HigherReconstruction.DiagonalBRTVLiteralJointStalkSecondRelation21
import HigherReconstruction.DiagonalBRTVNativeChainConeSourceProjection31

/-! The chain inclusion of the same J'[1] into the actual Cone(U).
The right middle slot is the original product inr map and the
remaining three coordinates are zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita CategoryTheory
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
open BoundedCoh SYStalk.StalkBounded
open DiagonalTower (Chain)

universe u
variable {R : Type u} [CommRing R]

def literalJointCohStalkLastIn21 (B J : Coh R) :
    Chain (object J).cochain (object (literalSuppliedJointCoh21 B J)).cochain :=
  SYStalk.StalkComplex.morphism (M:=J) (N:=literalSuppliedJointCoh21 B J)
    (LinearMap.inr R B.M J.M)

theorem literalJointCohStalkFirst_lastIn21 (B J : Coh R) (i : ℤ) (z : (object J).cochain.X i) :
    (literalJointCohStalkFirst21 B J).app i ((literalJointCohStalkLastIn21 B J).app i z) = 0 := by
  by_cases hi : i = 0
  · subst i
    rfl
  · letI : Subsingleton ((object B).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial B i hi
    exact Subsingleton.elim _ _

theorem literalJointCohStalkSecond_lastIn21 (B J : Coh R) (i : ℤ) (z : (object J).cochain.X i) :
    (literalJointCohStalkSecond21 B J).app i ((literalJointCohStalkLastIn21 B J).app i z) = z := by
  by_cases hi : i = 0
  · subst i
    rfl
  · letI : Subsingleton ((object J).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial J i hi
    exact Subsingleton.elim _ _

variable {k I : Type u} [Field k] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
variable (J' S' : Coh R) (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
variable (g : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalJointProjectedDoubleConeInclude21 :
    nativeShift31 (object J') 1 ⟶ literalJointProjectedDoubleCone21 s J' S' top g := by
  let A := object (s.entryCok Q.down)
  let B := object (s.entryCok T.down)
  let J := object J'
  let j := literalJointCohStalkLastIn21 (s.entryCok T.down) J'
  exact (show Chain (nativeShift31 J 1).cochain
      (literalJointProjectedDoubleCone21 s J' S' top g).cochain from {
    app i := (0 : J.cochain.X (i+1) →ₗ[R] B.cochain.X i × A.cochain.X (i+1)).prod
      ((j.app (i+1)).prod (0 : J.cochain.X (i+1) →ₗ[R] A.cochain.X (i+1+1)))
    comm i z := by
      change (literalJointProjectedDoubleCone21 s J' S' top g).cochain.d i
        ((0,0),(j.app (i+1) z,0)) =
        ((0,0),(j.app (i+1+1) ((nativeShift31 J 1).cochain.d i z),0))
      rw [literalJointProjectedDoubleCone_d21 s J' S' top g i 0 0 (j.app (i+1) z) 0,
        actualNativeShiftOneSigned_d31]
      have hi : (literalJointCohStalkFirst21 (s.entryCok T.down) J').app (i+1)
          (j.app (i+1) z) = 0 := literalJointCohStalkFirst_lastIn21 (s.entryCok T.down) J' (i+1) z
      simp only [map_zero, id_eq, add_zero, neg_zero, sub_zero, hi, j.comm (i+1) z, map_neg]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · let dz : (object J').cochain.X (i+1+1) := (object J').cochain.d (i+1) z
          change -(j.app (i+1+1) dz) = -(j.app (i+1+1) dz)
          rfl
        · rfl })

#print axioms literalJointCohStalkLastIn21
#print axioms literalJointCohStalkFirst_lastIn21
#print axioms literalJointCohStalkSecond_lastIn21
#print axioms literalJointProjectedDoubleConeInclude21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
