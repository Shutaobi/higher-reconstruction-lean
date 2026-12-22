import HigherReconstruction.D5GeoOddBound

/-!
Nakayama is used on the O-lattice, not on the K-vector space
view of the folded algebra. The K-span of sandwiches is already
an O-submodule because the outer coefficient can absorb every scalar.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

open Parity
namespace Fold

open ResidueDual ResidueDual.Series
variable [Algebra (O K) R]
    {M : Type u} [AddCommGroup M] [Module K M] [Module (O K) M]
    [IsScalarTower K (O K) M] (π : X.B ≃ₗ[K] M)
    (scalar : ∀ (a : O K) (x : X.B), π (X.L (algebraMap (O K) R a) x) = a • π x)

def generated (π : X.B ≃ₗ[K] M)
    (scalar : ∀ (a : O K) (x : X.B), π (X.L (algebraMap (O K) R a) x) = a • π x)
    (w : W) : Submodule (O K) M where
  carrier := {m | (π.symm m).val ∈ X.sandwiches w}
  zero_mem' := by change (π.symm 0).val ∈ X.sandwiches w; rw [map_zero]; exact Submodule.zero_mem _
  add_mem' {x y} hx hy := by
    change (π.symm (x+y)).val ∈ X.sandwiches w
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  smul_mem' a m hm := by
    change (π.symm (a • m)).val ∈ X.sandwiches w
    have e : π.symm (a • m)=X.L (algebraMap (O K) R a) (π.symm m) := by
      apply π.injective
      rw [scalar,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    rw [e]
    exact stable hm (algebraMap (O K) R a)

variable {ρ : Special X Y} (d : ρ.Realizes (algebraMap (O K) R PowerSeries.X))

include scalar d

theorem entire [Module.Finite (O K) M] {w : W} (hw : w ∈ X.B)
    (dim : Module.finrank K (M ⧸ atX K M) ≤ Module.finrank K ((X.sandwiches w).map ρ.r.toLinearMap)) :
    X.B ≤ X.sandwiches w := by
  have h : ∀ m : M, ∃ y, m-(PowerSeries.X:O K) • y ∈ generated π scalar w := by
    intro m
    obtain ⟨b,rfl⟩ := π.surjective m
    have rb : ρ.r b.val ∈ (X.sandwiches w).map ρ.r.toLinearMap := by
      rw [image_eq π scalar d hw dim]
      exact ⟨_,b.property,rfl⟩
    obtain ⟨x,hx,eq⟩ := rb
    let y : X.B := ⟨x,inside hw hx⟩
    have hy : coordinates π ρ (π b-π y)=0 := by
      rw [map_sub,coordinates_apply,coordinates_apply,sub_eq_zero]
      exact eq.symm
    obtain ⟨a,ha⟩ := (kernel π scalar d _).mp hy
    change (PowerSeries.X:O K) • a=π b-π y at ha
    refine ⟨a,?_⟩
    change (π.symm (π b-(PowerSeries.X:O K) • a)).val ∈ X.sandwiches w
    rw [ha,sub_sub_cancel,LinearEquiv.symm_apply_apply]
    exact hx
  intro z hz
  have u := cover _ h (π ⟨z,hz⟩)
  change (π.symm (π ⟨z,hz⟩)).val ∈ X.sandwiches w at u
  rwa [LinearEquiv.symm_apply_apply] at u

end Fold

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
