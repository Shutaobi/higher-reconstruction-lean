import HigherReconstruction.DiagonalClassCompose

/-!
# The canonical comparisons of arbitrary K-injective replacements

A leg out of R is characterized uniquely by its composite with the
resolution unit. This yields the cocycle condition without choosing
mutually compatible point-set lifts.
-/
namespace HigherReconstruction.DiagonalClasses
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n m t : ℤ}

namespace Change
variable (R S T : Resolution M)

def leg : H (maps R.J S.J) 0 :=
  (iso (before R.unit S.J) (S.localizes _ _ R.unit R.iso) 0).symm (arrowClass S.unit)

theorem leg_spec : compose (add_zero 0) (leg R S) (arrowClass R.unit) = arrowClass S.unit := by
  rw [compose_arrow]
  exact (iso _ (S.localizes _ _ R.unit R.iso) 0).apply_symm_apply _

theorem leg_ext {x y : H (maps R.J S.J) n}
    (h : compose (add_zero n) x (arrowClass R.unit) =
      compose (add_zero n) y (arrowClass R.unit)) : x=y := by
  rw [compose_arrow,compose_arrow] at h
  exact (onH_bij (before R.unit S.J) (S.localizes _ _ R.unit R.iso) n).1 h

theorem leg_refl : leg R R = idClass R.J := by
  apply leg_ext R R
  rw [leg_spec,id_compose]

theorem leg_trans : compose (add_zero 0) (leg S T) (leg R S) = leg R T := by
  apply leg_ext R T
  rw [compose_assoc _ _ (add_zero 0) (add_zero 0),leg_spec,leg_spec,leg_spec]

theorem leg_inverse : compose (add_zero 0) (leg S R) (leg R S) = idClass R.J := by
  rw [leg_trans,leg_refl]

#print axioms leg_spec
#print axioms leg_trans
#print axioms leg_inverse
end Change
end
end HigherReconstruction.DiagonalClasses
