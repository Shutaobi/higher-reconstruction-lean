import HigherReconstruction.DiagonalPointHZeroMap
import HigherReconstruction.HHBarCharUpperSpan

/-!
# The graded homotopy category of finite framed matrix factorizations
Homogeneous maps already carry the shifts; no abstract triangulated
or Krull–Schmidt theorem is required.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.KS
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts)
universe u v w z
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 100000

abbrev ZMap (U V : Probe A p) (i : ℤ) := cycles (H U V) i
abbrev Hom (U V : Probe A p) (i : ℤ) := DiagonalClasses.H (H U V) i

theorem closed (e : i+j=n) (x : ZMap V W i) (y : ZMap U V j) :
    (H U W).d n (op e x.val y.val) = 0 := by
  rw [op_d,show (H V W).d i x.val = 0 from x.property,
    show (H U V).d j y.val = 0 from y.property,map_zero,LinearMap.zero_apply,
    map_zero,twist_zero,zero_add]

theorem left (e : i+j=n) {x : Ar V W i} (hx : x ∈ boundaries (H V W) i)
    (y : ZMap U V j) : op e x y.val ∈ boundaries (H U W) n := by
  obtain ⟨r,rfl⟩ : ∃ r : ℤ, i=r+1 := ⟨i-1,by omega⟩
  obtain ⟨rfl⟩ : r+j+1=n := by omega
  obtain ⟨z,rfl⟩ := (boundary_at _).mp hx
  apply (boundary_at _).mpr
  refine ⟨op rfl z y.val,?_⟩
  rw [op_d,show (H U V).d j y.val=0 from y.property,map_zero,twist_zero,add_zero]

theorem right (e : i+j=n) (x : ZMap V W i)
    {y : Ar U V j} (hy : y ∈ boundaries (H U V) j) :
    op e x.val y ∈ boundaries (H U W) n := by
  obtain ⟨r,rfl⟩ : ∃ r : ℤ, j=r+1 := ⟨j-1,by omega⟩
  obtain ⟨rfl⟩ : i+r+1=n := by omega
  obtain ⟨z,rfl⟩ := (boundary_at _).mp hy
  apply (boundary_at _).mpr
  refine ⟨twist i (op rfl x.val z),?_⟩
  rw [twist_map,op_d,show (H V W).d i x.val=0 from x.property,map_zero,
    LinearMap.zero_apply,zero_add]
  unfold twist
  split <;> simp

def zcomp (e : i+j=n) (x : ZMap V W i) (y : ZMap U V j) : ZMap U W n :=
  ⟨op e x.val y.val,closed e x y⟩

def comp (e : i+j=n) (x : Hom V W i) (y : Hom U V j) : Hom U W n :=
  cls (H U W) n (zcomp e (pick _ _ x) (pick _ _ y))

theorem comp_cls (e : i+j=n) (x : ZMap V W i) (y : ZMap U V j) :
    comp e (cls (H V W) i x) (cls (H U V) j y) = cls (H U W) n (zcomp e x y) := by
  apply congr_two (zcomp e) _ _ (cls_pick (cls (H V W) i x)) (cls_pick (cls (H U V) j y))
  · intro a a' b h
    have t := left e h b
    rwa [map_sub,LinearMap.sub_apply] at t
  · intro a b b' h
    have t := right e a h
    rwa [map_sub] at t

theorem reassoc (e : i+j=n) (d : n+q=t) (e' : j+q=l) (d' : i+l=t)
    (x : Hom W Z i) (y : Hom V W j) (z : Hom U V q) :
    comp d (comp e x y) z = comp d' x (comp e' y z) := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective z
  rw [comp_cls,comp_cls,comp_cls,comp_cls]
  rfl

def ident (U : Probe A p) : Hom U U 0 := cls (H U U) 0 ⟨idP U,idP_closed U⟩

theorem units (x : Hom U V i) :
    comp (zero_add i) (ident V) x = x ∧ comp (add_zero i) x (ident U) = x := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  rw [ident,ident,comp_cls,comp_cls]
  exact ⟨rfl,rfl⟩

theorem end_mul (x y : H0 (endDG U)) :
    (show Hom U U 0 from x * y) = comp (zero_add 0) x y := rfl

#print axioms comp_cls
#print axioms reassoc
#print axioms units
end HigherReconstruction.PointRecovery.KS
end
