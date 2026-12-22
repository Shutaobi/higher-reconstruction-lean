import HigherReconstruction.DiagonalBRTVExactSameQuotientExtendsScalar21
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftNewQuotientCompare21
import HigherReconstruction.DiagonalBRTVLiteralShiftMiddleProjective21

/-! An ordinary R-linear read of the very same S' as a literal signed
suspension Coker suffices for scalar extension across the original j'.
The known presentation is used only for comparison over that S'.
No reverse extension, chosen stable inverse or triangulated comparison
is used as an input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalOtherSlice_extendsScalar_ofSameSignedCoker21
    (aAff : Affine F) (J' S' : Coh R) [Module.Projective R J'.M]
    (top : Slice R (s.entryCok Q.down).M J'.M S'.M)
    (L : Z2.Label F)
    (e : (s.entryCok (Factor.literalSuspendFactor31 L.down)).M ≃ₗ[R] S'.M) :
    top.Extends R := by
  let row := literalSignedShiftSlice21 s L aAff
  let ref : Slice R (s.entryCok L.down).M (s.literalShiftFreeCoh31 L.down).M S'.M := {
    i := row.i
    p := e.toLinearMap.comp row.p
    inj := row.inj
    onto := e.surjective.comp row.onto
    exactness := by
      intro z
      change e (row.p z) = 0 ↔ ∃ x, row.i x = z
      constructor
      · intro hz
        have h : row.p z = 0 := e.injective (hz.trans (map_zero e).symm)
        exact (row.exactness z).mp h
      · intro hz
        rw [(row.exactness z).mpr hz, map_zero] }
  letI : Module.Projective R (s.literalShiftFreeCoh31 L.down).M :=
    literalShiftFreeCoh_projective21 s L.down
  have hRef : ref.Extends R := by
    change row.Extends R
    intro ell
    obtain ⟨ell0,h0⟩ := literalSignedShift_extendsScalar21 s L aAff.nonzerodivisor ell
    exact ⟨ell0, LinearMap.congr_fun h0⟩
  exact Slice.extendsScalar_of_sameTargetProjectiveSlices21 top ref hRef

#print axioms literalOtherSlice_extendsScalar_ofSameSignedCoker21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
