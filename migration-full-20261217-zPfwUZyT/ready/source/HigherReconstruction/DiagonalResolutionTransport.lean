import HigherReconstruction.DiagonalClassBilinear
import HigherReconstruction.DiagonalResolutionLeg

/-! # Canonical, coordinate-free multiplicative transport between K-injectives -/
namespace HigherReconstruction.DiagonalClasses
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n m t : ℤ}

namespace Change
variable (R S T : Resolution M)

def move (x : H (maps R.J R.J) n) : H (maps S.J S.J) n :=
  compose (zero_add n) (leg R S) (compose (add_zero n) x (leg S R))

theorem move_spec (x : H (maps R.J R.J) n) :
    compose (add_zero n) (move R S x) (leg R S) = compose (zero_add n) (leg R S) x := by
  rw [move,compose_assoc _ _ (add_zero n) (zero_add n),
    compose_assoc _ _ (add_zero 0) (add_zero n),leg_inverse,compose_id]

theorem move_unique (x : H (maps R.J R.J) n) (y : H (maps S.J S.J) n)
    (h : compose (add_zero n) y (leg R S) = compose (zero_add n) (leg R S) x) :
    y = move R S x := by
  have e := congrArg (fun z : H (maps R.J S.J) n => compose (add_zero n) z (leg S R)) h
  dsimp only at e
  rw [compose_assoc _ _ (add_zero 0) (add_zero n),leg_inverse,compose_id,
    compose_assoc _ _ (add_zero n) (zero_add n)] at e
  exact e

theorem move_refl (x : H (maps R.J R.J) n) : move R R x = x := by
  rw [move,leg_refl,compose_id,id_compose]

theorem move_trans (x : H (maps R.J R.J) n) : move S T (move R S x) = move R T x := by
  apply move_unique
  rw [← leg_trans R S T,← compose_assoc (add_zero n) (add_zero n) (add_zero 0) (add_zero n),
    move_spec,compose_assoc _ _ (add_zero n) (zero_add n),move_spec,
    ← compose_assoc (add_zero 0) (zero_add n) (zero_add n) (zero_add n)]

def equivalence (n : ℤ) : H (maps R.J R.J) n ≃ₗ[Λ] H (maps S.J S.J) n where
  toFun := move R S
  invFun := move S R
  left_inv x := (move_trans R S R x).trans (move_refl R x)
  right_inv y := (move_trans S R S y).trans (move_refl S y)
  map_add' x y := by rw [move,add_compose,compose_add];rfl
  map_smul' c x := by rw [move,smul_compose,compose_smul];rfl

theorem move_one : move R S (idClass R.J) = idClass S.J := by
  rw [move,id_compose,leg_inverse]

theorem move_mult (x : H (maps R.J R.J) n) (y : H (maps R.J R.J) m) :
    move R S (mult x y) = mult (move R S x) (move R S y) := by
  change move R S (compose rfl x y) = compose rfl (move R S x) (move R S y)
  symm
  apply move_unique
  rw [compose_assoc _ _ (add_zero m) rfl,move_spec,
    ← compose_assoc (add_zero n) rfl (zero_add m) rfl,move_spec,
    compose_assoc _ _ rfl (zero_add (n+m))]

#print axioms equivalence
#print axioms move_one
#print axioms move_mult
end Change
end
end HigherReconstruction.DiagonalClasses
