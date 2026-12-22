import HigherReconstruction.DiagonalBRTVNativeQuasiLiftAt31

/-! A genuine quasi map lifts the boundary of a cycle with a
controlled primitive. Correct the initial primitive by a closed lift
of its discrepancy using the same quasi map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalTower
universe u v
variable {k : Type u} [Field k] {D E : Cochain.{u,v} k} (f : Chain D E)

theorem actualNativeQuasi_detectAt21 (hf : Quasi f) {n m : ℤ} (e : n+1=m)
    (x : D.X m) (hx : D.d m x = 0) (b : E.X n)
    (hb : cast (congrArg E.X e) (E.d n b) = f.app m x) :
    ∃ a : D.X n, cast (congrArg D.X e) (D.d n a) = x := by
  subst m
  exact hf.detect n x hx ⟨b,hb⟩

theorem actualNativeQuasi_controlledBoundary21 (hf : Quasi f) {n l m : ℤ}
    (e : n+1=l) (e' : l+1=m) (x : D.X m) (hx : D.d m x = 0)
    (b : E.X l) (hb : cast (congrArg E.X e') (E.d l b) = f.app m x) :
    ∃ a : D.X l, cast (congrArg D.X e') (D.d l a) = x ∧
      ∃ z : E.X n, cast (congrArg E.X e) (E.d n z) = f.app l a-b := by
  subst m
  subst l
  obtain ⟨a,ha⟩ := actualNativeQuasi_detectAt21 f hf rfl x hx b hb
  change D.d (n+1) a = x at ha
  change E.d (n+1) b = f.app (n+1+1) x at hb
  have hv : E.d (n+1) (f.app (n+1) a-b) = 0 := by
    rw [map_sub,f.comm,ha,hb,sub_self]
  obtain ⟨c,hc,z,hz⟩ := hf.lift n (f.app (n+1) a-b) hv
  refine ⟨a-c,?_,z,?_⟩
  · change D.d (n+1) (a-c) = x
    rw [map_sub,ha,hc,sub_zero]
  · change E.d n z = f.app (n+1) (a-c)-b
    rw [map_sub]
    calc
      _ = (f.app (n+1) c + E.d n z) - f.app (n+1) c := by abel
      _ = _ := by rw [hz]; abel

#print axioms actualNativeQuasi_detectAt21
#print axioms actualNativeQuasi_controlledBoundary21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
