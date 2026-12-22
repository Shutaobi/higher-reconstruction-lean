import HigherReconstruction.DiagonalOrthogonalShift

/-! # Both directions of a signed suspension preserve orthogonality -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights DiagonalTriangle
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {C D E : Cochain.{u,v} Λ} {M N P J : ModuleR Q} {n q t : ℤ}
variable {Y : Q.Obj}

namespace Up
variable (s : Up M N)

theorem up_closed : (maps M N).d 1 s.up = 0 := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : q+1+1=t := by omega
  rw [maps_d s.up X (show 1+q=q+1 by omega),read_up,read_up,s.comm,
    twist,if_neg (by decide : ¬(1:ℤ)%2=0),sub_self]
  rfl

theorem down_closed : (maps N M).d (-1) s.down = 0 := by
  apply graded_ext
  intro X q t e x
  obtain ⟨a,rfl⟩ : ∃ a : ℤ,q=a+1 := ⟨q-1,by omega⟩
  obtain ⟨rfl⟩ : a+1=t := by omega
  rw [maps_d s.down X (show -1+(a+1)=a by omega),read_down,read_down,
    twist,if_neg (by decide : ¬(-1:ℤ)%2=0)]
  apply (s.app X (a+1)).injective
  change s.app X (a+1) (_ - -_) = s.app X (a+1) 0
  rw [map_sub,map_neg,map_zero,LinearEquiv.apply_symm_apply]
  have h := s.comm X a ((s.app X a).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h,neg_neg,sub_self]

theorem down_up : times (show -1+1=(0:ℤ) by omega) s.down s.up = one M := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : q=t := by omega
  rw [times_at _ _ _ _ _ (show 1+q=q+1 by omega),read_up,read_down,
    LinearEquiv.symm_apply_apply]
  rfl

theorem up_down : times (show 1+ -1=(0:ℤ) by omega) s.up s.down = one N := by
  apply graded_ext
  intro X q t e x
  obtain ⟨rfl⟩ : q=t := by omega
  obtain ⟨a,rfl⟩ : ∃ a : ℤ,q=a+1 := ⟨q-1,by omega⟩
  rw [times_at _ _ _ _ _ (show -1+(a+1)=a by omega),read_down,read_up,
    LinearEquiv.apply_symm_apply]
  rfl

theorem orthogonal_iff (s : Up M N) : Orthogonal Y M ↔ Orthogonal Y N :=
  ⟨fun h => h.retract s.down s.up (by omega) s.down_closed s.up_closed s.up_down,
    fun h => h.retract s.up s.down (by omega) s.up_closed s.down_closed s.down_up⟩

def suspension (P : ModuleR Q) : Up (suspend P) P where
  app X n := LinearEquiv.refl _ _
  natural := by intros; rfl
  comm X n x := (neg_neg _).symm

#print axioms orthogonal_iff
#print axioms suspension
end Up
end
end HigherReconstruction.DiagonalEnriched
