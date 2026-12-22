import HigherReconstruction.DiagonalEnhancementCone

/-! The backward cohomology map of the one actual left Stitch leg on a
fixed Boolean pair. Both colours and their supplied matches are retained.
There is no inverse assertion for the underlying chain map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Stitch
open DiagonalClasses (cls onH onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {X Y : Bool → S} (m : ∀ a, L.Match (X a) (Y a))

def leftBackwardH21 (a b : Bool) (n : ℤ) :
    (L.full X).Hom a b n ≃ₗ[k] (bridge m).Hom a b n :=
  (LinearEquiv.ofBijective (onH ((left m).f a b) n)
    (onH_bij ((left m).f a b) ((left m).quasi a b) n)).symm

theorem leftBackwardH_read21 (a b : Bool) (n : ℤ) (x : (L.full X).Hom a b n) :
    onH ((left m).f a b) n (leftBackwardH21 m a b n x) = x :=
  (leftBackwardH21 m a b n).symm_apply_apply x

theorem leftBackwardH_comp21 {a b c : Bool} {p q n : ℤ}
    (e : p+q=n) (x : (L.full X).Hom b c p) (y : (L.full X).Hom a b q) :
    leftBackwardH21 m a c n ((L.full X).comp e x y) =
      (bridge m).comp e (leftBackwardH21 m b c p x) (leftBackwardH21 m a b q y) := by
  apply (onH_bij ((left m).f a c) ((left m).quasi a c) n).injective
  calc
    _ = (L.full X).comp e x y := leftBackwardH_read21 m a c n _
    _ = (L.full X).comp e
        (onH ((left m).f b c) p (leftBackwardH21 m b c p x))
        (onH ((left m).f a b) q (leftBackwardH21 m a b q y)) := by
      rw [leftBackwardH_read21 m b c p x,leftBackwardH_read21 m a b q y]
    _ = _ := ((left m).composition e
      (leftBackwardH21 m b c p x) (leftBackwardH21 m a b q y)).symm

theorem leftBackwardH_ident21 (a : Bool) :
    leftBackwardH21 m a a 0 ((L.full X).ident a) = (bridge m).ident a := by
  apply (onH_bij ((left m).f a a) ((left m).quasi a a) 0).injective
  exact (leftBackwardH_read21 m a a 0 _).trans ((left m).identity a).symm

theorem leftBackwardH_closedCross21 (d e : ℤ)
    (x : (L.full X).ZMap true false d) (y : (L.full X).ZMap false true (-e)) :
    leftBackwardH21 m false false (d + -e)
        (cls ((L.full X).hom false false) (d + -e) ((L.full X).zcomp rfl x y)) =
      (bridge m).comp rfl
        (leftBackwardH21 m true false d (cls ((L.full X).hom true false) d x))
        (leftBackwardH21 m false true (-e) (cls ((L.full X).hom false true) (-e) y)) := by
  rw [← (L.full X).comp_cls rfl x y]
  exact leftBackwardH_comp21 m rfl _ _

#print axioms leftBackwardH21
#print axioms leftBackwardH_read21
#print axioms leftBackwardH_comp21
#print axioms leftBackwardH_ident21
#print axioms leftBackwardH_closedCross21
end HigherReconstruction.PointRecovery.Morita.Table.Stitch
end
