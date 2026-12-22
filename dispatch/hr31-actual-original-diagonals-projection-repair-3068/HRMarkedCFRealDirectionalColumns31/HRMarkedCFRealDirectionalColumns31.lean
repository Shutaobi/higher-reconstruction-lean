import HigherReconstruction.HRMarkedCFRealOriginalInsertionRows31

/-! Evaluation of the literal factor row on one original coordinate
direction; `none` is the zero direction from the other factor. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {a m : ℕ}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 140000

def cfRealFactorDirectionalPair31 (B : Factor a m) (x : B.X (K:=K)) (j : Option B.Axis)
    (v : Fin a ⊕ Fin m) : CFRealPointDirection31 K :=
  (cfRealFactorPoint31 B x v,match j with | none => 0 | some j => cfRealFactorVelocity31 B j v)

theorem cfRealFactorDirectionalGround31 (B : Factor a m) (x : B.X (K:=K)) (j : Option B.Axis)
    (v : Fin m) :
    let p := cfRealFactorDirectionalPair31 B x j (.inr v)
    p = ((p.1.1,0),(p.2.1,0)) := by
  apply Prod.ext
  · exact Prod.ext rfl (cfRealFactorPoint_ground31 B x v)
  · apply Prod.ext
    · rfl
    · cases j with
      | none => rfl
      | some j => exact cfRealFactorVelocity_ground31 (K:=K) B j v

theorem cfRealFactorDirectionalRow_some31 (B : Factor a m) (x : B.X (K:=K)) (i j : B.Axis) :
    cfRealFactorSourceForm31 (B.edge i) (cfRealFactorDirectionalPair31 B x (some j)) =
      (B.rows x) i j :=
  cfRealFactorCoordinateRow31 B x i j

theorem cfRealFactorDirectionalRow_none31 (B : Factor a m) (x : B.X (K:=K)) (i : B.Axis) :
    cfRealFactorSourceForm31 (B.edge i) (cfRealFactorDirectionalPair31 B x none) = 0 :=
  cfRealAmbientProp_zero31 _ _

#print axioms cfRealFactorDirectionalGround31
#print axioms cfRealFactorDirectionalRow_some31
#print axioms cfRealFactorDirectionalRow_none31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
