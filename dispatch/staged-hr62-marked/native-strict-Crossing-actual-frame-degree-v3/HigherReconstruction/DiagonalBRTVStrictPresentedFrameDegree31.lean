import HigherReconstruction.HHBarElevPresented

/-! A strict dg map acts on the actual two displayed homogeneous frames.
The field-restriction on the dg map is the identity. No homotopy inverse
or assertion about a different model is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.DiagonalTower
universe u v w w'
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  (f : DiagonalDGA.Morphism (RingHom.id k) D E)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 105000

def strictFrameDegree31 (n : ℤ) : Fiber k g (n-1) →ₗ[k] Fiber k h (n-1) where
  toFun x := (V.frame n).symm (f.f.app n (U.frame n x))
  map_add' x y := by simp only [map_add]
  map_smul' a x := by simp only [map_smul, RingHom.id_apply]

theorem strictFrameDegree_code31 (n : ℤ) (x : D.c.X n) :
    (U.strictFrameDegree31 V f n ((U.frame n).symm x)).val =
      V.code n (f.f.app n x) := by
  change ((V.frame n).symm (f.f.app n (U.frame n ((U.frame n).symm x)))).val =
    ((V.frame n).symm (f.f.app n x)).val
  rw [LinearEquiv.apply_symm_apply]

theorem strictFrameDegree_d31 (n : ℤ) (x : D.c.X n) :
    unary s (U.strictFrameDegree31 V f n ((U.frame n).symm x)).val =
      (U.strictFrameDegree31 V f (n+1) ((U.frame (n+1)).symm (D.c.d n x))).val := by
  rw [U.strictFrameDegree_code31 V f n x,
    U.strictFrameDegree_code31 V f (n+1) (D.c.d n x), V.diff_code]
  exact congrArg (V.code (n+1)) (f.f.comm n x)

#print axioms strictFrameDegree31
#print axioms strictFrameDegree_code31
#print axioms strictFrameDegree_d31
end HigherReconstruction.Characteristic.Unfold.Presented
