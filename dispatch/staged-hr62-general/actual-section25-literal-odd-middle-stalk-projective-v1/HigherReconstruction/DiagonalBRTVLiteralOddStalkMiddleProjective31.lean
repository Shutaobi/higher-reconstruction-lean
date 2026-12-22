import HigherReconstruction.DiagonalBRTVLiteralShiftSameOddFibreFree31
import HigherReconstruction.DiagonalBRTVLiteralOddStalkConeProjection31

/-! Termwise projectivity of the actual middle stalk of the literal
odd sequence. The only nontrivial term is the very same R-free parity
quotient; at the other terms use the actual subsingleton stalk slots. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)

theorem actualLiteralOddStalkMiddle_nativeProjective31 :
    NativeBoundedProjective31 (object (s.literalShiftFreeCoh31 Q)) := by
  let P := s.literalShiftFreeCoh31 Q
  letI : Module.Free R P.M := actualLiteralShiftFreeCoh_free_of_sameOdd31 s Q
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

#print axioms actualLiteralOddStalkMiddle_nativeProjective31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
