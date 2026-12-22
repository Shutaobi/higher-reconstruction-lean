import HigherReconstruction.DiagonalResolutionAction

/-! # Evaluation at any cycle commutes with the canonical change of resolution -/
namespace HigherReconstruction.DiagonalClasses
noncomputable section
open DiagonalRight DiagonalTower DiagonalEnriched
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n m t : ℤ}

open DiagonalAction DiagonalWeights
namespace Change
variable {X : Q.Obj}

variable (R S : Resolution M)

theorem move_square (x : H (maps R.J R.J) n) :
    onH (out S) n (move R S x) =
      compose (zero_add n) (leg R S) (onH (out R) n x) := by
  change onH (before S.unit S.J) n (move R S x) =
    compose (zero_add n) (leg R S) (onH (before R.unit R.J) n x)
  rw [← compose_arrow, ← compose_arrow, ← leg_spec R S,
    ← compose_assoc (add_zero n) (add_zero n) (add_zero 0) (add_zero n), move_spec,
    compose_assoc _ _ (add_zero n) (zero_add n)]

theorem move_act (y : cycles (M.c X) 0) (x : H (maps R.J R.J) n) :
    act S (X := X) y n (move R S x) = act R (X := X) y n x := by
  obtain ⟨z,hz⟩ := (exacts (maps R.J S.J) 0).mkQ_surjective (leg R S)
  obtain ⟨v,hv⟩ := (exacts (M.c X) n).mkQ_surjective (act R (X := X) y n x)
  have ha := (act_spec R (X := X) y x).symm
  rw [← hv,onH_cls] at ha
  apply (onH_bij (S.unit.atObj X) (S.iso X) n).1
  rw [act_spec,move_square,← hz,← hv]
  exact (test_composition (M := M) (X := X) z y _ _ ha).trans (leg_cycle R S (X := X) z hz v)

#print axioms move_square
#print axioms move_act
end Change
end
end HigherReconstruction.DiagonalClasses
