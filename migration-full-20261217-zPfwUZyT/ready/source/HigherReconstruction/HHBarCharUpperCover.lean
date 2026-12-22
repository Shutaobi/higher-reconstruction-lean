import HigherReconstruction.HHBarCharUpperBridge

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

/-! A degreewise surjective projection between genuine complexes.
The acyclicity argument first lifts the diagonal, then corrects the
remaining closed off-diagonal by a cycle; no coherent inverse homotopy
on the two sides has been assumed. -/
namespace Bridge
variable {C D E : Cochain.{u,v} A} (a : Chain C E) (b : Chain D E)

theorem correct (qa : Quasi a) (n : ℤ) (x : C.X (n+1)) (z : E.X n)
    (hx : C.d (n+1) x=0) (hz : a.app (n+1) x=E.d n z) :
    ∃ w : C.X n, ∃ h : E.X (n-1), C.d n w=x ∧
      a.app n w - atD E (n-1) n (by omega) h = z := by
  obtain ⟨v,hv⟩ := qa.detect n x hx ⟨z,hz.symm⟩
  have hc : E.d n (a.app n v - z) = 0 := by rw [map_sub,a.comm,hv,hz,sub_self]
  obtain ⟨u,hu,h⟩ := boundary_lift a qa _ hc
  obtain ⟨y,hy⟩ := h
  exact ⟨v-u,y,by rw [map_sub,hv,hu,sub_zero],by rw [map_sub,hy]; abel⟩

theorem cover_snd (qa : Quasi a) : Cover (snd a b) where
  onto n x := ⟨(0,x,0),rfl⟩
  acyclic := by
    rintro n ⟨x,y,z⟩ hz hy
    change y=0 at hy
    subst y
    obtain ⟨z,rfl⟩ := (up E n).surjective z
    obtain ⟨hx,_,e⟩ := (d_zero a b).mp hz
    change a.app (n+1) x - b.app (n+1) 0 = _ at e
    rw [map_zero,sub_zero] at e
    change a.app (n+1) x = atD E (n+1-1) (n+1) _ (up E n z) at e
    rw [up_d] at e
    obtain ⟨w,h,hw,eh⟩ := correct a qa _ _ _ hx e
    refine ⟨(w,0,h),?_,rfl⟩
    change (C.d n w,D.d n 0,up E n (a.app n w-b.app n 0-atD E _ _ _ h)) = _
    rw [map_zero,map_zero,sub_zero,hw,eh]

theorem cover_fst (qb : Quasi b) : Cover (fst a b) where
  onto n x := ⟨(x,0,0),rfl⟩
  acyclic := by
    rintro n ⟨x,y,z⟩ hz hx
    change x=0 at hx
    subst x
    obtain ⟨z,rfl⟩ := (up E n).surjective z
    obtain ⟨_,hy,e⟩ := (d_zero a b).mp hz
    change a.app (n+1) 0 - b.app (n+1) y =
      atD E (n+1-1) (n+1) _ (up E n z) at e
    rw [map_zero,zero_sub,up_d] at e
    obtain ⟨w,h,hw,eh⟩ := correct b qb n (-y) z (by rw [map_neg];exact neg_eq_zero.mpr hy)
      (by rw [map_neg,e])
    refine ⟨(0,-w,h),?_,rfl⟩
    change (C.d n 0,D.d n (-w),up E n (a.app n 0-b.app n (-w)-atD E _ _ _ h)) = _
    rw [map_zero,map_zero,map_neg,map_neg,hw,neg_neg,zero_sub,neg_neg,eh]

#print axioms cover_snd
#print axioms cover_fst
end Bridge


end Characteristic.Upper
end HigherReconstruction
