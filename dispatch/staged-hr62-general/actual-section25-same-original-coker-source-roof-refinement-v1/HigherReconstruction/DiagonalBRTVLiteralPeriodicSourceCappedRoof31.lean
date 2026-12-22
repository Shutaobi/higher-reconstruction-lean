import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceBrutalLift31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceCappedExtend31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceCappedQuasi31
import HigherReconstruction.DiagonalBRTVNativeCochainQuasiCancelRight31

/-! A specified original source quasi roof of the same Coker admits
the literal, sufficiently long finite capped source as a refinement.
The map is the retained projective lift extended through a zero slot. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh DiagonalTower SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool) (n : ℕ)

theorem actualLiteralFreeSourceCappedRoof31 {U : BoundedCoh R}
    (hLift : NativeBoundedProjectiveLiftStacks0649_31 R) (hn : -(n : ℤ) < U.lower)
    (p : U ⟶ object (actualLiteralConnectingCokerAt31 s Q initial 0)) (hp : (quasiIso R) p) :
    ∃ f : actualLiteralFreeSourceCapped31 s Q a initial n ⟶ U, (quasiIso R) f ∧
      f ≫ p = (show actualLiteralFreeSourceCapped31 s Q a initial n ⟶
        object (actualLiteralConnectingCokerAt31 s Q initial 0) from actualLiteralFreeSourceCappedAug31 s Q a initial n) := by
  obtain ⟨g,hg⟩ := actualLiteralFreeSourceBrutalLift31 s Q a initial n hLift p hp
  let C := actualLiteralFreeSourceCapped31 s Q a initial n
  let M := actualLiteralConnectingCokerAt31 s Q initial 0
  let f : C ⟶ U := actualLiteralFreeSourceCappedExtend31 s Q a initial n hn g
  have e := actualLiteralFreeSourceCappedExtend_aug31 s Q a initial n hn p g hg
  have hcomp : Quasi (show Chain C.cochain (object M).cochain from f ≫ p) := by
    rw [show f ≫ p = (show C ⟶ object M from actualLiteralFreeSourceCappedAug31 s Q a initial n) from e]
    exact actualLiteralFreeSourceCappedAug_quasi31 s Q a initial n
  exact ⟨f, actualNativeCochainQuasiCancelRight31 f p hp hcomp, e⟩

#print axioms actualLiteralFreeSourceCappedRoof31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
