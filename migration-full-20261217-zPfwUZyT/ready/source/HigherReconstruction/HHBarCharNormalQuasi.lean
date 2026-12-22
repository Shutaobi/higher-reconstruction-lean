import HigherReconstruction.DiagonalTowerComplex

/-! A uniform proof for the inclusion of a subcomplex by reducing
a cochain whose differential is already in the smaller complex. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Strata
open DiagonalTower
universe u v
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M) (sq : ∀ x, d (d x) = 0)
    (A B : ℤ → Submodule R M)
    (a : ∀ n, ∀ x ∈ A n, d x ∈ A (n+1))
    (b : ∀ n, ∀ x ∈ B n, d x ∈ B (n+1))
    (h : ∀ n, A n ≤ B n)

def chain : Cochain.{u,v} R where
  X n := A n
  d n := (d.comp (A n).subtype).codRestrict (A (n+1)) fun x => a n _ x.property
  dd _ x := Subtype.ext (sq x.val)

def incl : DiagonalTower.Chain (chain d sq A a) (chain d sq B b) where
  app n := Submodule.inclusion (h n)
  comm _ _ := rfl

theorem quasi
    (norm : ∀ n, ∀ x ∈ B n, d x ∈ A (n+1) → ∃ v ∈ B (n-1), x - d v ∈ A n) :
    Quasi (incl d sq A B a b h) := by
  constructor
  · intro n y hy
    have he : d y.val = 0 := congrArg Subtype.val hy
    obtain ⟨v,hv,hv'⟩ := norm (n+1) y.val y.property (by rw [he]; exact (A _).zero_mem)
    rw [add_sub_cancel_right] at hv
    exact ⟨⟨_,hv'⟩,Subtype.ext (show d (y.val - d v) = 0 by rw [map_sub,he,sq,sub_zero]),
      ⟨v,hv⟩,Subtype.ext (sub_add_cancel y.val (d v))⟩
  · rintro n x _ ⟨w,hw⟩
    have e : d w.val = x.val := congrArg Subtype.val hw
    obtain ⟨v,_,hv⟩ := norm n w.val w.property (by rw [e]; exact x.property)
    exact ⟨⟨_,hv⟩,Subtype.ext (show d (w.val - d v) = x.val by rw [map_sub,sq,sub_zero,e])⟩

#print axioms quasi
end HigherReconstruction.Characteristic.K.Strata
