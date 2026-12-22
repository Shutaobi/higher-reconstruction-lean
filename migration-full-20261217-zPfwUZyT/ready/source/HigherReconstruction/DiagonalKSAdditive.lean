import HigherReconstruction.DiagonalKSGraded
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

theorem comp_add (e : i+j=n) (x : Hom V W i) (y z : Hom U V j) :
    comp e x (y+z) = comp e x y + comp e x z := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective z
  rw [← map_add,comp_cls,comp_cls,comp_cls,← map_add]
  exact congrArg (cls (H U W) n) (Subtype.ext (map_add (op e x.val) y.val z.val))

theorem add_comp (e : i+j=n) (x y : Hom V W i) (z : Hom U V j) :
    comp e (x+y) z = comp e x z + comp e y z := by
  obtain ⟨x,rfl⟩ := (exacts _ _).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts _ _).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (exacts _ _).mkQ_surjective z
  rw [← map_add,comp_cls,comp_cls,comp_cls,← map_add]
  exact congrArg (cls (H U W) n) (Subtype.ext (DFunLike.congr_fun
    (map_add (op e) x.val y.val) z.val))

def post (e : i+j=n) (x : Hom V W i) : Hom U V j →+ Hom U W n where
  toFun := comp e x
  map_add' := comp_add e x
  map_zero' := by
    have h := comp_add (U:=U) e x 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

def pre (e : i+j=n) (x : Hom U V j) : Hom V W i →+ Hom U W n where
  toFun y := comp e y x
  map_add' _ _ := add_comp e _ _ x
  map_zero' := by
    have h := add_comp (W:=W) e 0 0 x
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem comp_zero (e : i+j=n) (x : Hom V W i) :
    comp e x (0 : Hom U V j) = 0 := map_zero (post e x)

theorem zero_comp (e : i+j=n) (x : Hom U V j) :
    comp e (0 : Hom V W i) x = 0 := map_zero (pre e x)

theorem comp_sum {B : Type*} [Fintype B] (e : i+j=n) (x : Hom V W i) (f : B → Hom U V j) :
    comp e x (∑ b, f b) = ∑ b, comp e x (f b) := map_sum (post e x) f Finset.univ

theorem sum_comp {B : Type*} [Fintype B] (e : i+j=n) (f : B → Hom V W i) (x : Hom U V j) :
    comp e (∑ b, f b) x = ∑ b, comp e (f b) x := map_sum (pre e x) f Finset.univ

#print axioms comp_sum
#print axioms sum_comp
end HigherReconstruction.PointRecovery.KS
end
