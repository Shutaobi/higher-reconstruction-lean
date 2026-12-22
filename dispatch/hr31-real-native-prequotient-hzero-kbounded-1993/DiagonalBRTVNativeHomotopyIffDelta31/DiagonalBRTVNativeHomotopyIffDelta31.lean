import HigherReconstruction.DiagonalBRTVNativeHomotopyMinus

/-! The old K^b homotopy relation is exactly the boundary relation of the
native bounded Hom, with the sign and both degree transports fixed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeMinus
open DiagonalTower (Chain)
open NativeHomotopy (NativeHomotopic)
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

private theorem nativeMinusBack31 (i : ℤ) : target (i+1) (-1) = i := by
  rw [target_eq]
  omega

theorem nativeHomotopic_of_delta31 {f g : Chain A.cochain B.cochain}
    (a : Homogeneous A B (-1)) (ha : delta (-1) a = f.app-g.app) :
    NativeHomotopic (A:=A) (B:=B) f g := by
  refine ⟨fun i => (castComponent B (nativeMinusBack31 i)).comp (a (i+1)),?_⟩
  intro i x
  have hd := LinearMap.congr_fun (congrFun ha (i+1)) x
  have hs : degreeSign R (-1:ℤ) = -1 := by simp [degreeSign]
  rw [delta_eval,hs,neg_one_smul,sub_neg_eq_add] at hd
  change f.app (i+1) x - g.app (i+1) x =
    B.cochain.d i (castComponent B (nativeMinusBack31 i) (a (i+1) x)) +
      castComponent B (nativeMinusBack31 (i+1)) (a (i+1+1) (A.cochain.d (i+1) x))
  rw [castComponent_d]
  exact hd.symm

theorem nativeHomotopy_iff_delta31 (f g : Chain A.cochain B.cochain) :
    NativeHomotopic (A:=A) (B:=B) f g ↔
      ∃ a : Homogeneous A B (-1), delta (-1) a = f.app-g.app :=
  ⟨nativeHomotopic_has_delta,fun ⟨a,ha⟩ => nativeHomotopic_of_delta31 a ha⟩

#print axioms nativeHomotopic_of_delta31
#print axioms nativeHomotopy_iff_delta31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeMinus
end
