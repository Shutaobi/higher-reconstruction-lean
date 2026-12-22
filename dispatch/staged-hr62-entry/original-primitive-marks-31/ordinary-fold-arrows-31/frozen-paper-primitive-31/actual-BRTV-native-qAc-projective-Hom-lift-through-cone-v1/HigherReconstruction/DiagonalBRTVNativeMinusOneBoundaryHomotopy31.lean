import HigherReconstruction.DiagonalBRTVActualBoundedAcyclicHomotopy31
import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy

/-! Reindex the *same* degree-minus-one bound into the originally
chosen native chain homotopy, respecting both signs and casts. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R] {P A : BoundedCoh R}

theorem nativeHomotopic_of_minusOneBoundary31
    (f g : Chain P.cochain A.cochain) (h : Homogeneous P A (-1))
    (e : delta (-1) h = f.app - g.app) :
    NativeHomotopy.NativeHomotopic (A:=P) (B:=A) f g := by
  refine ⟨fun i => (castComponent A (boundedAcyclicHomotopy_succ_target31 i)).comp (h (i+1)),?_⟩
  intro i x
  have hs : degreeSign R (-1:ℤ) = -1 := by simp [degreeSign]
  have he : delta (-1) h (i+1) x = f.app (i+1) x - g.app (i+1) x := by
    simpa only [Pi.sub_apply,LinearMap.sub_apply] using LinearMap.congr_fun (congrFun e (i+1)) x
  rw [delta_eval,hs,neg_one_smul,sub_neg_eq_add] at he
  change f.app (i+1) x - g.app (i+1) x =
    A.cochain.d i (castComponent A (boundedAcyclicHomotopy_succ_target31 i) (h (i+1) x)) +
      castComponent A (boundedAcyclicHomotopy_succ_target31 (i+1)) (h (i+1+1) (P.cochain.d (i+1) x))
  rw [castComponent_d]
  exact he.symm

#print axioms nativeHomotopic_of_minusOneBoundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
