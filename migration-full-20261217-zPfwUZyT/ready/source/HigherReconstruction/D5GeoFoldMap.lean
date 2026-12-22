import HigherReconstruction.D5GeoFold
import HigherReconstruction.D5GeoCubeTransport

/-!
Transport induced by the actual quotient of the generic fibre.
The only coefficient input is the separate identification of each
odd part with the dual of its own principal parts, as in §5.2.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

open ResidueDual
variable [Algebra (O K) R] [Algebra (O K) S]

structure Dual (X : Fold K R W) [Algebra (O K) R] where
  pair : X.B ≃ₗ[K] (Principal K R →ₗ[K] K)
  left : ∀ a b z, pair (X.L a b) z =
    pair b (onPrincipal (LinearMap.mulRight (O K) a) z)
  right : ∀ a b z, pair (X.D a b) z =
    pair b (onPrincipal (LinearMap.mulLeft (O K) a) z)

namespace Dual

variable [IsScalarTower K (O K) R] [IsScalarTower K (O K) S]
  (p : Dual X) (q : Dual Y) (h : Cube.Fixes φ)

def compare : X.B ≃ₗ[K] Y.B :=
  p.pair.trans (((Cube.bar h).arrowCongr (LinearEquiv.refl K K)).trans q.pair.symm)

theorem compare_apply (b : X.B) (z : Principal K S) :
    q.pair (p.compare q h b) z = p.pair b ((Cube.bar h).symm z) := by
  simp only [compare,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem compare_bar (b : X.B) (z : Principal K R) :
    q.pair (p.compare q h b) (Cube.bar h z) = p.pair b z := by
  rw [compare_apply,LinearEquiv.symm_apply_apply]

theorem compare_left (a : R) (b : X.B) :
    p.compare q h (X.L a b) = Y.L (φ a) (p.compare q h b) := by
  apply q.pair.injective
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (Cube.bar h).surjective z
  rw [compare_bar,p.left,q.left,← Cube.bar_right,compare_bar]

theorem compare_right (a : R) (b : X.B) :
    p.compare q h (X.D a b) = Y.D (φ a) (p.compare q h b) := by
  apply q.pair.injective
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (Cube.bar h).surjective z
  rw [compare_bar,p.right,q.right,← Cube.bar_left,compare_bar]

def even : EvenChange X Y φ :=
  EvenChange.form φ (p.compare q h) (p.compare_left q h) (p.compare_right q h)

theorem even_odd (b : X.B) : (p.even q h).ψ b = p.compare q h b := by
  change EvenChange.assemble φ (p.compare q h) b = _
  simpa only [map_zero,zero_add] using EvenChange.assemble_sum φ (p.compare q h) 0 b

theorem mixed (a a' : R) (b : W) :
    (p.even q h).ψ (X.i a * b * X.i a') =
      Y.i (φ a) * (p.even q h).ψ b * Y.i (φ a') := by
  rw [EvenChange.right,EvenChange.left]

end Dual

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
