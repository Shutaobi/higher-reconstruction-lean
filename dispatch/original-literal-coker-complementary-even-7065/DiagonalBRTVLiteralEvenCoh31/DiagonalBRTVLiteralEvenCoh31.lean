import HigherReconstruction.DiagonalBRTVLiteralEvenCoker31
import HigherReconstruction.DiagonalBRTVLiteralShiftCoh31
import HigherReconstruction.DiagonalBRTVLiteralFactorEntryCokPresentation31

/-! Descend the complementary sequence on the very same Fibre and
factor, with right endpoint the original entryCok and not its shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

def actualLiteralEvenFreeCoh31 : Coh R where
  M := Factor.actualLiteralEvenFree31 Q
  mod := s.descend (Factor.actualLiteralEvenFree_killed31 Q)
  finite := by
    letI := Q.finite 0
    letI : Module.Finite (P k I) (Factor.actualLiteralEvenFree31 Q) :=
      Module.Finite.of_surjective (LinearMap.range (Factor.actualLiteralEvenScalar31 Q)).mkQ
        (Submodule.mkQ_surjective _)
    exact s.finite_descend (Factor.actualLiteralEvenFree_killed31 Q)

def actualLiteralEvenInclR31 :
    (s.literalShiftCokCoh31 Q).M →ₗ[R] (s.actualLiteralEvenFreeCoh31 Q).M :=
  s.descendMap (Factor.literalShiftCok_killed31 Q) (Factor.actualLiteralEvenFree_killed31 Q)
    (Factor.actualLiteralEvenIncl31 Q)

def actualLiteralEvenProjR31 :
    (s.actualLiteralEvenFreeCoh31 Q).M →ₗ[R] (s.entryCok Q).M :=
  s.descendMap (Factor.actualLiteralEvenFree_killed31 Q) Q.killed (Factor.actualLiteralEvenProj31 Q)

theorem actualLiteralEvenInclR_mk31 (u : Q.size.part (P k I) (-1)) :
    actualLiteralEvenInclR31 s Q ((LinearMap.range Q.d₀).mkQ u) =
      (LinearMap.range (Factor.actualLiteralEvenScalar31 Q)).mkQ (Q.d₁ u) :=
  Factor.actualLiteralEvenIncl_mk31 Q u

theorem actualLiteralEvenProjR_mk31 (u : Q.size.part (P k I) 0) :
    actualLiteralEvenProjR31 s Q ((LinearMap.range (Factor.actualLiteralEvenScalar31 Q)).mkQ u) =
      (LinearMap.range Q.d₁).mkQ u :=
  Factor.actualLiteralEvenProj_mk31 Q u

theorem actualLiteralEvenInclR_injective31 [Fintype I] (a : Affine F) :
    Function.Injective (actualLiteralEvenInclR31 s Q) :=
  Factor.actualLiteralEvenIncl_injective31 Q (literalFactorDOneInjective_of_affine31 a Q)

theorem actualLiteralEvenProjR_surjective31 : Function.Surjective (actualLiteralEvenProjR31 s Q) :=
  Factor.actualLiteralEvenProj_surjective31 Q

theorem actualLiteralEvenCoh_exact31 (z : (s.actualLiteralEvenFreeCoh31 Q).M) :
    actualLiteralEvenProjR31 s Q z = 0 ↔ ∃ x, actualLiteralEvenInclR31 s Q x = z :=
  Factor.actualLiteralEvenCoker_exact31 Q z

#print axioms actualLiteralEvenFreeCoh31
#print axioms actualLiteralEvenInclR_mk31
#print axioms actualLiteralEvenProjR_mk31
#print axioms actualLiteralEvenInclR_injective31
#print axioms actualLiteralEvenProjR_surjective31
#print axioms actualLiteralEvenCoh_exact31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
