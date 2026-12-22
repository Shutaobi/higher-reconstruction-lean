import HigherReconstruction.DiagonalMoritaTable
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

namespace Table
variable (L : Table.{u,v,w} k S) {U V W : S}

abbrev ZMap (U V : S) (i : ℤ) := cycles (L.hom U V) i
abbrev Hom (U V : S) (i : ℤ) := DiagonalClasses.H (L.hom U V) i

theorem compose_closed (e : i+j=n) (x : ZMap L V W i) (y : ZMap L U V j) :
    (L.hom U W).d n (L.m e x.val y.val) = 0 := by
  rw [L.leibniz,show (L.hom V W).d i x.val = 0 from x.property,
    show (L.hom U V).d j y.val = 0 from y.property,map_zero,LinearMap.zero_apply,
    map_zero,twist_zero,zero_add]

theorem left (e : i+j=n) {x : (L.hom V W).X i} (hx : x ∈ boundaries (L.hom V W) i)
    (y : ZMap L U V j) : L.m e x y.val ∈ boundaries (L.hom U W) n := by
  obtain ⟨r,rfl⟩ : ∃ r : ℤ, i=r+1 := ⟨i-1,by omega⟩
  obtain ⟨rfl⟩ : r+j+1=n := by omega
  obtain ⟨z,rfl⟩ := (boundary_at _).mp hx
  apply (boundary_at _).mpr
  refine ⟨L.m rfl z y.val,?_⟩
  rw [L.leibniz,show (L.hom U V).d j y.val=0 from y.property,map_zero,twist_zero,add_zero]

theorem right (e : i+j=n) (x : ZMap L V W i)
    {y : (L.hom U V).X j} (hy : y ∈ boundaries (L.hom U V) j) :
    L.m e x.val y ∈ boundaries (L.hom U W) n := by
  obtain ⟨r,rfl⟩ : ∃ r : ℤ, j=r+1 := ⟨j-1,by omega⟩
  obtain ⟨rfl⟩ : i+r+1=n := by omega
  obtain ⟨z,rfl⟩ := (boundary_at _).mp hy
  apply (boundary_at _).mpr
  refine ⟨twist i (L.m rfl x.val z),?_⟩
  rw [twist_map,L.leibniz,show (L.hom V W).d i x.val=0 from x.property,map_zero,
    LinearMap.zero_apply,zero_add]
  unfold twist
  split <;> simp

def zcomp (e : i+j=n) (x : ZMap L V W i) (y : ZMap L U V j) : ZMap L U W n :=
  ⟨L.m e x.val y.val,compose_closed L e x y⟩

def comp (e : i+j=n) (x : Hom L V W i) (y : Hom L U V j) : Hom L U W n :=
  cls (L.hom U W) n (zcomp L e (pick _ _ x) (pick _ _ y))

theorem comp_cls (e : i+j=n) (x : ZMap L V W i) (y : ZMap L U V j) :
    comp L e (cls (L.hom V W) i x) (cls (L.hom U V) j y) = cls (L.hom U W) n (zcomp L e x y) := by
  apply congr_two (zcomp L e) _ _ (cls_pick (cls (L.hom V W) i x)) (cls_pick (cls (L.hom U V) j y))
  · intro a a' b h
    have t := left L e h b
    rwa [map_sub,LinearMap.sub_apply] at t
  · intro a b b' h
    have t := right L e a h
    rwa [map_sub] at t

def ident (U : S) : Hom L U U 0 := cls (L.hom U U) 0 ⟨L.id U,L.closed U⟩

def Split (U V : S) : Prop :=
  ∃ (x : Hom L U V 0) (y : Hom L V U 0), comp L (zero_add 0) y x = L.ident U

#print axioms comp_cls
end Table
end HigherReconstruction.PointRecovery.Morita
end
