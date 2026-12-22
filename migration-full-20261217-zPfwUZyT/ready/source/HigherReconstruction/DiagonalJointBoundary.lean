import HigherReconstruction.DiagonalJointLifting

/-! # Transport of exactness for strictly commuting pairs of coderivations -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace BarArrow
variable (F : BarArrow X Y)

theorem joint_sub {x z : Op k A} {y w : Op k B} (j : F.Joint x y) (i : F.Joint z w) :
    F.Joint (x-z) (y-w) := by
  intro v
  rw [LinearMap.sub_apply,LinearMap.sub_apply,j v,i v,map_sub]

theorem joint_zero (e : F.Extend) (v : F.Vertical) {x : X.cycles p} {y : Y.cycles p}
    (j : F.Joint x.val y.val) (h : X.cls p x = 0) : Y.cls p y = 0 := by
  obtain ⟨a,ha,ex⟩ := (X.cls_zero x).mp h
  obtain ⟨b,hb,i⟩ := e ha
  have ia := F.joint_diff i (p-1)
  rw [ex] at ia
  let z : Y.cycles p := ⟨Y.diff (p-1) b,Y.boundary_mem hb⟩
  have k := F.joint_sub j ia
  rw [sub_self] at k
  obtain ⟨d,hd,_,eq⟩ := v (p:=p) (b:=(y-z).val) (y-z).property.1 (y-z).property.2 k
  refine (Y.cls_zero y).mpr ⟨d+b,Submodule.add_mem (forms _ _ _) hd hb,?_⟩
  rw [map_add,eq]
  exact sub_add_cancel y.val z.val

theorem joint_reflect (i : Function.Injective F.f) (s : F.Repair)
    {x : X.cycles p} {y : Y.cycles p} (j : F.Joint x.val y.val)
    (h : Y.cls p y = 0) : X.cls p x = 0 := by
  obtain ⟨b,hb,ey⟩ := (Y.cls_zero y).mp h
  rw [← ey] at j
  obtain ⟨a,d,ha,_,t⟩ := s hb j
  have e := F.joint_diff t (p-1)
  rw [map_sub,show Y.diff (p-1) (Y.diff (p-1-1) d) = 0 by
    simpa only [sub_add_cancel] using Y.diff_square (p-1-1) d,sub_zero] at e
  refine (X.cls_zero x).mpr ⟨a,ha,?_⟩
  apply LinearMap.ext
  intro v
  exact i ((e v).symm.trans (j v))

theorem joint_unique (e : F.Extend) (v : F.Vertical) {x z : X.cycles p} {y w : Y.cycles p}
    (j : F.Joint x.val y.val) (i : F.Joint z.val w.val) (h : X.cls p x = X.cls p z) :
    Y.cls p y = Y.cls p w := by
  have hx := (map_sub (X.cls p) x z).trans (sub_eq_zero.mpr h)
  exact sub_eq_zero.mp ((map_sub (Y.cls p) y w).symm.trans
    (F.joint_zero e v (x:=x-z) (y:=y-w) (F.joint_sub j i) hx))

#print axioms joint_zero
#print axioms joint_reflect
#print axioms joint_unique
end BarArrow
end HigherReconstruction.Characteristic
end
