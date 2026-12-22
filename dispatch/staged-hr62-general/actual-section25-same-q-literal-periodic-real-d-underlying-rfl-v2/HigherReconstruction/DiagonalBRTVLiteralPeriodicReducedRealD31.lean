import HigherReconstruction.DiagonalBRTVLiteralPeriodicReducedRealIso31
import HigherReconstruction.DiagonalBRTVFoldReducedPeriodicExact31

/-! The two same-π reduced maps really are the two reduced Fold
maps under the two coordinates coming from the same realization.
Both equalities are proved before applying any dual exactness. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalOrdinary
open PointRecovery PointRecovery.Morita DiagonalRight Axis.MatrixBar.FirstJet
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralPeriodicReducedDZero_real31 (x : (s.actualLiteralEvenFreeCoh31 Q).M) :
    actualLiteralPeriodicOddRealIso31 s Q (actualLiteralPeriodicReducedDZero31 s Q x) =
      foldReducedDZero31 s Q.realize (actualLiteralPeriodicEvenRealIso31 s Q x) := by
  obtain ⟨z,rfl⟩ := (LinearMap.range (Factor.actualLiteralEvenScalar31 Q)).mkQ_surjective x
  rw [actualLiteralPeriodicReducedDZero_mk31, actualLiteralPeriodicOddRealIso_mk31,
    actualLiteralPeriodicEvenRealIso_mk31]
  let m := actualLiteralPeriodicSameRealMatch31 Q
  change foldPartReduce31 s Q.realize (-1) (m.odd.symm (Q.d₀ z)) =
    foldPartReducedMap31 s Q.realize (Fold.d₀ Q.realize) (foldPartReduce31 s Q.realize 0 (m.even.symm z))
  rw [foldPartReducedMap31_read]
  apply congrArg (foldPartReduce31 s Q.realize (-1))
  apply m.odd.injective
  rw [m.odd.apply_symm_apply, m.right, m.even.apply_symm_apply]
  rfl

theorem actualLiteralPeriodicReducedDOne_real31 (x : (s.literalShiftFreeCoh31 Q).M) :
    actualLiteralPeriodicEvenRealIso31 s Q (actualLiteralPeriodicReducedDOne31 s Q x) =
      foldReducedDOne31 s Q.realize (actualLiteralPeriodicOddRealIso31 s Q x) := by
  obtain ⟨z,rfl⟩ := (LinearMap.range (Factor.literalShiftScalar31 Q)).mkQ_surjective x
  rw [actualLiteralPeriodicReducedDOne_mk31, actualLiteralPeriodicEvenRealIso_mk31,
    actualLiteralPeriodicOddRealIso_mk31]
  let m := actualLiteralPeriodicSameRealMatch31 Q
  change foldPartReduce31 s Q.realize 0 (m.even.symm (Q.d₁ z)) =
    foldPartReducedMap31 s Q.realize (Fold.d₁ Q.realize) (foldPartReduce31 s Q.realize (-1) (m.odd.symm z))
  rw [foldPartReducedMap31_read]
  apply congrArg (foldPartReduce31 s Q.realize 0)
  apply m.even.injective
  rw [m.even.apply_symm_apply, m.left, m.odd.apply_symm_apply]
  rfl

#print axioms actualLiteralPeriodicReducedDZero_real31
#print axioms actualLiteralPeriodicReducedDOne_real31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
