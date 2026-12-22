import HigherReconstruction.DiagonalBRTVLiteralEvenCohFree31
import HigherReconstruction.DiagonalBRTVLiteralEvenStalkConeProjection31

/-! Termwise projectivity of the even middle stalk, using exactly the
original even parity quotient identified as free in the same Fibre. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralEvenStalkMiddle_nativeProjective31 :
    NativeBoundedProjective31 (object (s.actualLiteralEvenFreeCoh31 Q)) := by
  let P := s.actualLiteralEvenFreeCoh31 Q
  letI : Module.Free R P.M := actualLiteralEvenFreeCoh_free31 s Q
  letI : Module.Projective R P.M := inferInstance
  intro i
  by_cases hi : i = 0
  · subst i
    exact inferInstanceAs (Module.Projective R P.M)
  · letI : Subsingleton ((object P).cochain.X i) :=
      SYStalk.StalkComplex.nonzero_degree_trivial P i hi
    refine Module.projective_def'.mpr ⟨0, ?_⟩
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

#print axioms actualLiteralEvenStalkMiddle_nativeProjective31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
