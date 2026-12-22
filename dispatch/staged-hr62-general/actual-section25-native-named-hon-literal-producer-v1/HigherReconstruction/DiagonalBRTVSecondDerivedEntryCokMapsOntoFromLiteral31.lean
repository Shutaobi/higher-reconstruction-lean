import HigherReconstruction.DiagonalBRTVNativeSecondCoherentStalkMapRead31
import HigherReconstruction.DiagonalBRTVLiteralCokerQPerfMapsOnto31
import HigherReconstruction.DiagonalBRTVActualSigmaFullOfNativeOnto31

/-! Producer of the exact named hOn field of the same literal
comparison. The actual original entry cokernel is the false
parity of each of the already specified literal factors. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh SYStalk.StalkBounded
universe u
variable (k : Type u) [Field k] {I R : Type u} [CommRing R] [Algebra k R] [Fintype I] {F : P k I}

theorem secondDerivedEntryCokMapsOnto_of_literalStacks0649_31
    (s : Fibre k R F) (a : Affine F) (hLift : NativeBoundedProjectiveLiftStacks0649_31 R) :
    SecondDerivedEntryCokMapsOnto31 k s := by
  intro Q T
  change Function.Surjective (fun f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M =>
    (qPerf31 R).map ((qAc R).map (show object (s.entryCok Q.down) ⟶ object (s.entryCok T.down)
      from StalkComplex.morphism f)))
  exact Fibre.actualLiteralCokerQPerfMapsOnto31 s Q.down T.down a hLift false false

#print axioms secondDerivedEntryCokMapsOnto_of_literalStacks0649_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
