import HigherReconstruction.DiagonalBRTVCWBoundedSingularMixed
import HigherReconstruction.DiagonalBRTVCWBoundedFirstY

/-! The fixed-stage portion of the canonical Chen--Wang Hom definition.
The original declarations from BoundedSingularStageComplex are moved
unchanged here, without needing compatibility with signed transitions.
There is one canonical stageComplex, not a second model. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStageComplex
open DiagonalTower (Cochain Chain)
open BoundedSingularStage (Carrier transitionStage transitionLinear)
open BoundedSingularInternal (internalStage internalLinear internal_first internal_stage_square)
open BoundedSingularExterior (exteriorStage exteriorLinear exterior_first exterior_stage_square)
open BoundedSingularMixed (mixed_stage_square)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

def stageDifferential (q : ℤ) (t : ℕ) : Carrier k A B t q →ₗ[k] Carrier k A B t (q+1) :=
  internalLinear k (A:=A) (B:=B) q t + exteriorLinear k (A:=A) (B:=B) q t

theorem stage_d_squared (q : ℤ) (t : ℕ) (a : Carrier k A B t q) :
    stageDifferential k (A:=A) (B:=B) (q+1) t (stageDifferential k (A:=A) (B:=B) q t a) = 0 := by
  simp only [stageDifferential, LinearMap.add_apply, map_add]
  change internalStage k (A:=A) (B:=B) (q+1) t (internalStage k q t a) +
      exteriorStage k (A:=A) (B:=B) (q+1) t (internalStage k q t a) +
      (internalStage k (A:=A) (B:=B) (q+1) t (exteriorStage k q t a) +
        exteriorStage k (A:=A) (B:=B) (q+1) t (exteriorStage k q t a)) = 0
  simpa only [internal_stage_square, exterior_stage_square, zero_add, add_zero] using mixed_stage_square k q t a

def stageComplex (A B : BoundedCoh R) (t : ℕ) : Cochain.{u,u} k where
  X := Carrier k A B t
  d q := stageDifferential k (A:=A) (B:=B) q t
  dd q a := stage_d_squared k (A:=A) (B:=B) q t a

theorem stage_zero_d (q : ℤ) (a : BoundedTheta.Carrier k A B q) :
    (stageComplex k A B 0).d q a = (BoundedFirstY.cochain k A B).d q a := by
  change internalStage k (A:=A) (B:=B) q 0 a + exteriorStage k (A:=A) (B:=B) q 0 a =
    BoundedInternal.internal k (A:=A) (B:=B) q a + BoundedExterior.exterior k (A:=A) (B:=B) q a
  rw [internal_first, exterior_first]

/-- The chain map into stage zero is the identity at every degree.
Composing with the actual direct-limit injection will realize ι. -/
def firstIngress (A B : BoundedCoh R) :
    Chain (BoundedFirstY.cochain k A B) (stageComplex k A B 0) where
  app _ := LinearMap.id
  comm q a := stage_zero_d k q a

#print axioms stageComplex
#print axioms firstIngress
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedSingularStageComplex
end
