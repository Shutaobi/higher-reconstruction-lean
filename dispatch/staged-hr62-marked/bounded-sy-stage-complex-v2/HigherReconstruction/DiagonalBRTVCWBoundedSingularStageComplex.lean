import HigherReconstruction.DiagonalBRTVCWBoundedSingularLocalComplex31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularExteriorTransition
import HigherReconstruction.DiagonalBRTVCWBoundedSingularInternalTransition

/-! The original signed chain transition (9.1) on the unchanged
canonical fixed-stage complex. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStageComplex
open DiagonalTower (Cochain Chain)
open BoundedSingularStage (Carrier transitionStage transitionLinear)
open BoundedSingularInternal (internalStage internalLinear internal_first internal_stage_square)
open BoundedSingularExterior (exteriorStage exteriorLinear exterior_first exterior_stage_square)
open BoundedSingularMixed (mixed_stage_square)
open BoundedSingularInternalTransition (transition_internal_square)
open BoundedSingularExteriorTransition (transition_exterior_square)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

def stageChain (A B : BoundedCoh R) (t : ℕ) :
    Chain (stageComplex k A B t) (stageComplex k A B (t+1)) where
  app q := transitionLinear k (A:=A) (B:=B) q t
  comm q a := by
    calc
      _ = transitionStage k (A:=A) (B:=B) (q+1) t (internalStage k q t a) +
          transitionStage k (A:=A) (B:=B) (q+1) t (exteriorStage k q t a) :=
        congrArg₂ (· + ·) (transition_internal_square k (A:=A) (B:=B) q t a)
          (transition_exterior_square k (A:=A) (B:=B) q t a)
      _ = _ := ((transitionLinear k (A:=A) (B:=B) (q+1) t).map_add
          (internalStage k q t a) (exteriorStage k q t a)).symm

#print axioms stageChain
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStageComplex
end
