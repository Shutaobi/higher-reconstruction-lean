import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaOnZero31
import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaHomogeneousD31
import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaHomogeneousM31
import HigherReconstruction.DiagonalBRTVCWOmegaActualSYTableEpsilon31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalDiff31

/-! Supply the actual WordTargetGen fields in the literal full SY dg
table. The ordinary generator is exactly original Θ, and ε is the
actual native perfect contraction. The named CW73 input remains
explicit; no comparison quasi-isomorphism is asserted. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedCoh
open BoundedQuotient
open BoundedSingularHom (CW73FirstDerivedHomInvariant31 j)
open BoundedTheta (thetaHomogeneous)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

def actualSYWordTargetGen31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    WordTargetGen31 k (nativePerfectK31 R) (actualSYTable31 k (R:=R)) (fun A => A) where
  onZero := actualSYThetaOnZero31 k (nativePerfectK31 R)
  eps := actualSYNativePerfectEpsilon31 k hCW

theorem actualSYWordTarget_zeroComm31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    WordTargetZeroComm31 k (nativePerfectK31 R) (actualSYWordTargetGen31 k hCW) := by
  intro A B q f
  exact thetaHomogeneous_j_d31 k q f

theorem actualSYWordTarget_id31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    WordTargetIdLaw31 k (nativePerfectK31 R) (actualSYWordTargetGen31 k hCW) := by
  intro A
  rfl

theorem actualSYWordTarget_zeroMul31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    WordTargetZeroMul31 k (nativePerfectK31 R) (actualSYWordTargetGen31 k hCW) := by
  intro A B C p q n e g f
  let E := (add_comm p q).trans e
  let u₀ := j k B C q 0 (thetaHomogeneous k q g)
  let v₀ := j k A B p 0 (thetaHomogeneous k p f)
  change j k A C n 0 (thetaHomogeneous k n (regrade E (compose g f))) =
    actualSYTableM31 k e u₀ v₀
  calc
    _ = omegaFullDegree31 k A C E (j k A C (p+q) 0 (thetaHomogeneous k (p+q) (compose g f))) :=
      thetaHomogeneous_j_regrade31 k E (compose g f)
    _ = omegaFullDegree31 k A C E (boundedCupFull31 k p q v₀ u₀) :=
      congrArg (omegaFullDegree31 k A C E) (thetaHomogeneous_j_comp31 k p q f g).symm
    _ = _ := (actualSYTableM31_apply k e u₀ v₀).symm

theorem actualSYWordTarget_epsDiff31 (hCW : CW73FirstDerivedHomInvariant31 k R) :
    WordTargetEpsDiff31 k (nativePerfectK31 R) (actualSYWordTargetGen31 k hCW) := by
  intro A hA
  exact actualSYNativePerfectEpsilon_d31 k hCW A hA

#print axioms actualSYWordTargetGen31
#print axioms actualSYWordTarget_zeroComm31
#print axioms actualSYWordTarget_id31
#print axioms actualSYWordTarget_zeroMul31
#print axioms actualSYWordTarget_epsDiff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
