import HigherReconstruction.D5GeoParityDescend

/-! Changing coordinates on either presentation of the same cohomology. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Parity
namespace Classes
universe u
variable {K : Type u} [Field K] {C : Complex K}
    {H J : Type u} [AddCommGroup H] [Module K H] [AddCommGroup J] [Module K J]
    (A : Classes C H) (B : Classes C J)

def identity (C : Complex K) : Morph C C where
  f := LinearMap.id
  g := LinearMap.id
  d _ := rfl
  e _ := rfl

def conversion : H →ₗ[K] J := (identity C).descend A B

theorem change_apply (z : C.Z) : A.conversion B (A.q z)=B.q z := (identity C).descend_apply A B z

theorem inverse (x : H) : B.conversion A (A.conversion B x)=x := by
  obtain ⟨z,rfl⟩ := A.onto x
  rw [change_apply,change_apply]

def equiv : H ≃ₗ[K] J :=
  LinearEquiv.ofLinear (A.conversion B) (B.conversion A)
    (LinearMap.ext (B.inverse A)) (LinearMap.ext (A.inverse B))

theorem equiv_apply (z : C.Z) : A.equiv B (A.q z)=B.q z := A.change_apply B z

def through (f : H ≃ₗ[K] J) : Classes C J where
  q := f.toLinearMap.comp A.q
  onto := f.surjective.comp A.onto
  zero x := (map_eq_zero_iff f f.injective).trans (A.zero x)

theorem through_apply (f : H ≃ₗ[K] J) (x : C.Z) : (A.through f).q x=f (A.q x) := rfl

end Classes
end Parity
end HigherReconstruction.D5Contact.Formal.Geometry
