import HigherReconstruction.DiagonalBRTVTest

/-! Use a genuine Quasi lift at an explicitly identified target degree.
The boundary remains the original differential and is transported
along the actual integer equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTower
open DiagonalClasses (cycles cls cls_eq onH onH_cls)
universe u v
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k} (f : Chain D E)

theorem actualNativeQuasi_liftAt31 (hf : Quasi f) {n m : ℤ} (e : n+1=m) (y : E.X m)
    (hy : E.d m y = 0) :
    ∃ x : D.X m, D.d m x = 0 ∧ ∃ w : E.X n,
      f.app m x + cast (congrArg E.X e) (E.d n w) = y := by
  subst m
  exact hf.lift n y hy

theorem actualNativeQuasiLift_classReadAt31 {n m : ℤ} (e : n+1=m)
    (x : cycles D m) (y : cycles E m) (w : E.X n)
    (h : f.app m x.val + cast (congrArg E.X e) (E.d n w) = y.val) :
    onH f m (cls D m x) = cls E m y := by
  subst m
  rw [onH_cls]
  apply (cls_eq _ _).mpr
  apply (DiagonalEnriched.boundary_at (D:=E) (n:=n) _).mpr
  refine ⟨-w,?_⟩
  change E.d n (-w) = f.app (n+1) x.val - y.val
  change f.app (n+1) x.val + E.d n w = y.val at h
  rw [map_neg,← h]
  abel

#print axioms actualNativeQuasi_liftAt31
#print axioms actualNativeQuasiLift_classReadAt31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
