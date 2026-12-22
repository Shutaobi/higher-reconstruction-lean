import HigherReconstruction.DiagonalBRTVLiteralFrobeniusExtendsAcrossCokerRow21
import HigherReconstruction.DiagonalBRTVActualAmbientPresentationOfDepth31
import HigherReconstruction.DiagonalBRTVActualEntryCokOfAmbientPresentation31
import HigherReconstruction.DiagonalSelectedTwAllCM

/-! Produce the actual reverse middle lift for the given exact row
ending at a genuine original MCM object S'. Identify its quotient
with an original Coker by the checked ambient presentation, but keep
the given inclusion j' and its source. No replacement of the supplied
row or assumption of a stable inverse is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2 FiniteQuotient.Recognition.Periodic
local notation "CMObj" => _root_.HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM.Objects
universe u
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def actualFixedShortRowChangeTarget21
    {R X Y Z Z' : Type u} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup Z'] [Module R Z'] (t : Slice R X Y Z) (e : Z ≃ₗ[R] Z') :
    Slice R X Y Z' where
  i := t.i
  p := e.toLinearMap.comp t.p
  inj := t.inj
  onto := e.surjective.comp t.onto
  exactness y := by
    have h : e (t.p y) = 0 ↔ t.p y = 0 := by
      constructor
      · intro hz
        exact e.injective (hz.trans (map_zero e).symm)
      · intro hz
        exact (congrArg e hz).trans (map_zero e)
    exact h.trans (t.exactness y)

variable {k I R : Type} [Field k] [CommRing R] [Algebra k R] [Fintype I]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (Q : Z2.Label F)

theorem literalFixedTopReverseMiddleLift_of_actualMCMQuotient21
    (aAff : Affine F) {d : ℕ} (hcard : Fintype.card I = d+1)
    (J' : Coh R) (S' : CMObj R d) (top : Slice R (s.entryCok Q.down).M J'.M S'.val.M) :
    ∃ v₀ : J'.M →ₗ[R] (s.literalShiftFreeCoh31 Q.down).M,
      ∀ x, v₀ (top.i x) = literalShiftInclR31 s Q.down x := by
  obtain ⟨P⟩ : Nonempty
      (_root_.HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre.AmbientPresentationOfCoh31 s S'.val) := by
    have hS : Subsingleton S'.val.M ∨ Depth.AtLeast R S'.val.M d := S'.property
    rcases hS with h₀ | h₁
    · exact ambientPresentationOfZero31 s S'.val h₀
    · exact ambientPresentationOfDepth31 s aAff d hcard S'.val h₁
  obtain ⟨T,⟨e⟩⟩ := actualEntryCokOfAmbientPresentation31 s S'.val P
  let A := s.entryCok Q.down
  let J := s.literalShiftFreeCoh31 Q.down
  let r : Slice R A.M J'.M (s.entryCok T.down).M := actualFixedShortRowChangeTarget21 top e.symm
  letI : Module.Projective R J.M := literalShiftFreeCoh_projective21 s Q.down
  exact literalFrobenius_extendsProjectiveAcrossCokerRow21 s T aAff A J' J r
    (literalShiftInclR31 s Q.down)

#print axioms literalFixedTopReverseMiddleLift_of_actualMCMQuotient21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
