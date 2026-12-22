import HigherReconstruction.DiagonalBRTVCWOmegaActualWordSYEvaluator31
import HigherReconstruction.DiagonalBRTVCWOmegaActualSYTableHZeroSame31

/-! The genuine word evaluation sends every native chain arrow to the
same closed Θ row in the full SY table, not merely to an equal class on
one selected pair. Both use the fixed stage-zero representative. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient PointRecovery.Morita
open DiagonalTower (Chain)
open DiagonalClasses (H cls)
open BoundedSingularHom (CW73FirstDerivedHomInvariant31 cochain thetaCycle)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (hCW : CW73FirstDerivedHomInvariant31 k R)
local notation "K" => nativePerfectK31 R

theorem actualSYWordThetaCycle_same31 {A B : BoundedCoh R} (f : A ⟶ B) :
    actualSYWordThetaCycle31 k hCW f =
      thetaCycle k (show Chain A.cochain B.cochain from f) := by
  apply Subtype.ext
  rw [actualSYWordThetaCycle_val31, actualSYThetaOnZero_apply31]
  rfl

theorem actualSYWordNative_map_same31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (((wordHZeroChainFunctor31 k K) ⋙
        (actualSYWordHZeroFunctor31 k hCW ⋙ actualSYHZeroFromTable31 k)).map f :
          H (cochain k A B) 0) =
      boundedThetaHZero31 k (show Chain A.cochain B.cochain from f) := by
  change (actualSYWordHZeroFunctor31 k hCW).map
    ((wordHZeroChainFunctor31 k K).map f) = _
  refine (actualSYWordHZeroFunctor_raw31 k hCW f).trans ?_
  exact congrArg (cls (cochain k A B) 0) (actualSYWordThetaCycle_same31 k hCW f)

theorem actualSYWordNative_functor_same31 :
    wordHZeroChainFunctor31 k K ⋙
        (actualSYWordHZeroFunctor31 k hCW ⋙ actualSYHZeroFromTable31 k) =
      nativeThetaHZeroFunctor31 k := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro A B f
  first
  | exact actualSYWordNative_map_same31 k hCW f
  | simpa using actualSYWordNative_map_same31 k hCW f

#print axioms actualSYWordThetaCycle_same31
#print axioms actualSYWordNative_map_same31
#print axioms actualSYWordNative_functor_same31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
