import HigherReconstruction.DiagonalKSThrough
import HigherReconstruction.DiagonalKSLocal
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

variable [IsLocalRing (H0 (endDG U))] [IsLocalRing (H0 (endDG V))]

theorem no_other_summand (e : j+i=0) (x : Hom U V i) (y : Hom V U j)
    (yx : comp e y x = ident U) : comp (show i+j=0 by omega) x y = ident V := by
  have d : i+j=0 := by omega
  let l : H0 (endDG V) := comp d x y
  have hx : comp (zero_add i) l x = x := by
    dsimp [l]
    rw [reassoc d (zero_add i) e (add_zero i),yx,(units x).2]
  have hm : l*l=l := by
    change comp (zero_add 0) l (comp d x y) = l
    rw [← reassoc (zero_add i) d d (zero_add 0),hx]
  have hn : l ≠ 0 := by
    intro h
    rw [h,zero_comp] at hx
    rw [← hx,comp_zero] at yx
    exact one_ne_zero (α:=H0 (endDG U)) yx.symm
  exact local_projection hm hn

theorem Through.unique {B : Type*} [Fintype B] (a : Through U V B) :
    ∃ (i j : ℤ) (e : i+j=0) (x : Hom U V i) (y : Hom V U j),
      comp (show j+i=0 by omega) y x = ident U ∧ comp e x y = ident V := by
  let f : B → H0 (endDG U) := fun r => comp (a.e r) (a.g r) (a.f r)
  have t : (∑ r, f r) = 1 := a.back
  obtain ⟨r,_,u,hu⟩ := unit_component Finset.univ f (by rw [t];exact isUnit_one)
  let y := comp (zero_add (a.j r)) (show Hom U U 0 from (↑u⁻¹ : H0 (endDG U))) (a.g r)
  have e := a.e r
  have hy : comp e y (a.f r) = ident U := by
    dsimp [y]
    rw [reassoc (zero_add _) e e (zero_add 0)]
    change (↑u⁻¹ : H0 (endDG U)) * f r = 1
    rw [← hu,Units.inv_mul]
  exact ⟨_,_,by omega,a.f r,y,hy,no_other_summand e (a.f r) y hy⟩

#print axioms no_other_summand
#print axioms Through.unique
end HigherReconstruction.PointRecovery.KS
end
