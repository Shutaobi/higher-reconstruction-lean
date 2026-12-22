import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceQAcShiftedVanishing31
import HigherReconstruction.DiagonalBRTVLiteralShiftedConnectingQAcExact31
import HigherReconstruction.DiagonalBRTVLiteralCokerIteratedConnecting31

/-! On the exact original Coker source, ask for the actual original
connecting step of either parity at a nonnegative shift. The previously
proved qAc zero Hom is used for its actual middle, so the signed
right-hand lift no longer assumes Hom vanishing separately. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u

/-- Only the size of the coordinate index changes; coefficients and the
original linear coordinates are not changed. -/
private def actualLiteralPostHitsRaiseCoordinates31 {R : Type u} [CommRing R] {J : Type} :
    (J → R) ≃ₗ[R] (ULift.{u} J → R) where
  toFun f j := f j.down
  invFun f j := f (ULift.up j)
  left_inv f := by
    funext j
    rfl
  right_inv f := by
    funext j
    cases j
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F) (a : Affine F)

theorem actualLiteralCokerConnectingStep_postHits31
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R) (source odd : Bool)
    (r : ℤ) (j : ℕ) (hr : r = (j : ℤ)) :
    Function.Surjective (fun b : (qAc R).obj (object (actualLiteralConnectingCokerAt31 s Q source 0)) ⟶
      (qAc R).obj (nativeShift31 (object (actualLiteralConnectingParityCoker31 s T odd)) r) =>
        b ≫ actualLiteralConnectingParityStep31 s T a odd r) := by
  subst r
  have hF : F ≠ 0 := by
    intro hz
    have h : F * (1 : P k I) = F * 0 := by simp only [hz,zero_mul]
    exact one_ne_zero (a.nonzerodivisor h)
  let M := actualLiteralConnectingCokerAt31 s Q source 0
  cases odd with
  | false =>
      exact actualLiteralEvenShiftedConnecting_postHits_of_middleHomSubsingleton31 s T a M (j : ℤ)
        (actualLiteralQAcCoker_toShiftedCoordinateStalk_subsingleton31 s Q a source hLift hF j
          (s.actualLiteralEvenFreeCoh31 T) ((actualLiteralPeriodicEvenRealIso31 s T).trans
            (actualLiteralPostHitsRaiseCoordinates31 (R:=R))))
  | true =>
      exact actualLiteralOddShiftedConnecting_postHits_of_middleHomSubsingleton31 s T a M (j : ℤ)
        (actualLiteralQAcCoker_toShiftedCoordinateStalk_subsingleton31 s Q a source hLift hF j
          (s.literalShiftFreeCoh31 T) ((actualLiteralPeriodicOddRealIso31 s T).trans
            (actualLiteralPostHitsRaiseCoordinates31 (R:=R))))

#print axioms actualLiteralPostHitsRaiseCoordinates31
#print axioms actualLiteralCokerConnectingStep_postHits31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
