import HigherReconstruction.DiagonalBRTVCWOmegaActualSYTable31
import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaOnZero31
import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaHomogeneousD31
import HigherReconstruction.DiagonalBRTVCWOmegaActualThetaHomogeneousM31
import HigherReconstruction.DiagonalBRTVBoundedNativeConeSplit31
import HigherReconstruction.DiagonalBRTVMarkedSplitCone31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSingularity31

/- Actual CW Θ sends the five graded splitting identities of the literal
native bounded cone to a represented Test in the same actual SY. No
arbitrary triangles, no second Orlov model, and no quasi-full faithfulness
of the functor from bounded complexes to the quotient is postulated.
The raw bounded "zero word" carriers are in a larger universe than the
SY table, so transport each homogeneous identity directly rather than
requiring the existing same-universe StrictConeFunctor31 interface. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open PointRecovery.Morita BoundedCoh BoundedQuotient
open BoundedSingularHom (Limit j thetaCycle)
open BoundedTheta (thetaHomogeneous)
open BoundedCoh.NativeCone31
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 2100000
local notation "T" => actualSYTable31 k (R:=R)

def nativeSYBoundedHomogeneous85 (q : ℤ) (f : Homogeneous A B q) :
    ((T).hom A B).X q :=
  actualSYThetaOnZero31 k (nativePerfectK31 R) A B q (ULift.up f)

theorem nativeSYBoundedHomogeneous_zero85 (q : ℤ) :
    nativeSYBoundedHomogeneous85 k (A:=A) (B:=B) q 0 = 0 :=
  map_zero (actualSYThetaOnZero31 k (nativePerfectK31 R) A B q)

theorem nativeSYBoundedHomogeneous_add85 (q : ℤ) (f g : Homogeneous A B q) :
    nativeSYBoundedHomogeneous85 k q (f+g) =
      nativeSYBoundedHomogeneous85 k q f + nativeSYBoundedHomogeneous85 k q g :=
  map_add (actualSYThetaOnZero31 k (nativePerfectK31 R) A B q) (ULift.up f) (ULift.up g)

theorem nativeSYBoundedHomogeneous_d85 (q : ℤ) (f : Homogeneous A B q) :
    ((T).hom A B).d q (nativeSYBoundedHomogeneous85 k q f) =
      nativeSYBoundedHomogeneous85 k (q+1) (delta q f) := by
  simp only [nativeSYBoundedHomogeneous85, actualSYThetaOnZero_apply31]
  exact thetaHomogeneous_j_d31 k q f

theorem nativeSYBoundedHomogeneous_id85 :
    nativeSYBoundedHomogeneous85 k 0 (idHom A) = (T).id A := rfl

theorem nativeSYBoundedHomogeneous_comp85 {p q n : ℤ} (e : p+q=n)
    (g : Homogeneous B C p) (f : Homogeneous A B q) :
    (T).m e (nativeSYBoundedHomogeneous85 k p g) (nativeSYBoundedHomogeneous85 k q f) =
      nativeSYBoundedHomogeneous85 k n
        (regrade ((add_comm q p).trans e) (compose g f)) := by
  change actualSYTableM31 k e _ _ = _
  simp only [nativeSYBoundedHomogeneous85, actualSYThetaOnZero_apply31]
  rw [actualSYTableM31_apply, thetaHomogeneous_j_comp31, ← thetaHomogeneous_j_regrade31]

private theorem nativeSYBoundedRegradeRefl85 {q : ℤ} (f : Homogeneous A B q) :
    regrade (rfl : q=q) f = f := by
  funext i
  apply LinearMap.ext
  intro z
  rfl

def nativeSYBoundedClosed85 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    (T).ZMap A B 0 :=
  ⟨nativeSYBoundedHomogeneous85 k 0 f, by
    change ((T).hom A B).d 0 (nativeSYBoundedHomogeneous85 k 0 f) = 0
    rw [nativeSYBoundedHomogeneous_d85, hf, nativeSYBoundedHomogeneous_zero85]⟩

variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)

def nativeSYOriginalConeTest85 : (T).Test A B (NativeCone31.cone f hf) where
  f := nativeSYBoundedClosed85 k f hf
  i := nativeSYBoundedClosed85 k (targetIn f hf) (targetIn_closed f hf)
  h := nativeSYBoundedHomogeneous85 k (-1) (sourceIn f hf)
  dh := by
    change ((T).hom A (NativeCone31.cone f hf)).d (-1)
      (nativeSYBoundedHomogeneous85 k (-1) (sourceIn f hf)) =
        (T).m (zero_add (0:ℤ)) (nativeSYBoundedHomogeneous85 k 0 (targetIn f hf))
          (nativeSYBoundedHomogeneous85 k 0 f)
    rw [nativeSYBoundedHomogeneous_d85, sourceIn_delta, nativeSYBoundedHomogeneous_comp85]
    change nativeSYBoundedHomogeneous85 k 0 (compose (targetIn f hf) f) =
      nativeSYBoundedHomogeneous85 k 0 (regrade rfl (compose (targetIn f hf) f))
    rw [nativeSYBoundedRegradeRefl85]

def nativeSYOriginalConeSplit85 : Table.SplitConeMatrix31 (nativeSYOriginalConeTest85 k f hf) where
  p := nativeSYBoundedHomogeneous85 k 0 (targetOut f hf)
  q := nativeSYBoundedHomogeneous85 k 1 (sourceOut f hf)
  pi := by
    change (T).m (zero_add (0:ℤ)) (nativeSYBoundedHomogeneous85 k 0 (targetOut f hf))
      (nativeSYBoundedHomogeneous85 k 0 (targetIn f hf)) = (T).id B
    rw [nativeSYBoundedHomogeneous_comp85]
    change nativeSYBoundedHomogeneous85 k 0 (regrade rfl
      (compose (targetOut f hf) (targetIn f hf))) = _
    rw [nativeSYBoundedRegradeRefl85, targetOut_targetIn, nativeSYBoundedHomogeneous_id85]
  pj := by
    change (T).m (zero_add (-1:ℤ)) (nativeSYBoundedHomogeneous85 k 0 (targetOut f hf))
      (nativeSYBoundedHomogeneous85 k (-1) (sourceIn f hf)) = 0
    rw [nativeSYBoundedHomogeneous_comp85]
    change nativeSYBoundedHomogeneous85 k (-1) (regrade rfl
      (compose (targetOut f hf) (sourceIn f hf))) = _
    rw [nativeSYBoundedRegradeRefl85, targetOut_sourceIn, nativeSYBoundedHomogeneous_zero85]
  qi := by
    change (T).m (add_zero (1:ℤ)) (nativeSYBoundedHomogeneous85 k 1 (sourceOut f hf))
      (nativeSYBoundedHomogeneous85 k 0 (targetIn f hf)) = 0
    rw [nativeSYBoundedHomogeneous_comp85]
    change nativeSYBoundedHomogeneous85 k 1 (regrade rfl
      (compose (sourceOut f hf) (targetIn f hf))) = _
    rw [nativeSYBoundedRegradeRefl85, sourceOut_targetIn, nativeSYBoundedHomogeneous_zero85]
  qj := by
    change (T).m (show (1:ℤ)+(-1)=0 by decide)
      (nativeSYBoundedHomogeneous85 k 1 (sourceOut f hf))
      (nativeSYBoundedHomogeneous85 k (-1) (sourceIn f hf)) = (T).id A
    rw [nativeSYBoundedHomogeneous_comp85]
    change nativeSYBoundedHomogeneous85 k 0 (regrade rfl
      (compose (sourceOut f hf) (sourceIn f hf))) = _
    rw [nativeSYBoundedRegradeRefl85, sourceOut_sourceIn, nativeSYBoundedHomogeneous_id85]
  split := by
    change (T).m (zero_add (0:ℤ)) (nativeSYBoundedHomogeneous85 k 0 (targetIn f hf))
      (nativeSYBoundedHomogeneous85 k 0 (targetOut f hf)) +
      (T).m (show (-1:ℤ)+1=0 by decide)
        (nativeSYBoundedHomogeneous85 k (-1) (sourceIn f hf))
        (nativeSYBoundedHomogeneous85 k 1 (sourceOut f hf)) = (T).id (NativeCone31.cone f hf)
    rw [nativeSYBoundedHomogeneous_comp85, nativeSYBoundedHomogeneous_comp85]
    change nativeSYBoundedHomogeneous85 k 0 (regrade rfl
        (compose (targetIn f hf) (targetOut f hf))) +
      nativeSYBoundedHomogeneous85 k 0 (regrade rfl
        (compose (sourceIn f hf) (sourceOut f hf))) = _
    rw [nativeSYBoundedRegradeRefl85, nativeSYBoundedRegradeRefl85,
      ← nativeSYBoundedHomogeneous_add85]
    change nativeSYBoundedHomogeneous85 k 0 (targetInOut31 f hf + sourceInOut31 f hf) = _
    rw [targetIn_targetOut_add_sourceIn_sourceOut, nativeSYBoundedHomogeneous_id85]

theorem nativeSYOriginalConeRepresents85 : (nativeSYOriginalConeTest85 k f hf).represents :=
  (nativeSYOriginalConeSplit85 k f hf).represents

#print axioms nativeSYBoundedHomogeneous_comp85
#print axioms nativeSYBoundedClosed85
#print axioms nativeSYOriginalConeTest85
#print axioms nativeSYOriginalConeSplit85
#print axioms nativeSYOriginalConeRepresents85

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
