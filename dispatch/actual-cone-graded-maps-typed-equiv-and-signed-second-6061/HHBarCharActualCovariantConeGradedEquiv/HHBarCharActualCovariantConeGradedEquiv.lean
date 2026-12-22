import HigherReconstruction.HHBarCharActualCovariantConeGradedMaps

/-! The covariant Hom into the actual cone splits by degree.
This does not assert that the two components split its differential. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalWeights

universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
variable {P M N : ModuleR Q} (f : Natural M N)

def actualCovariantConeGradedEquiv (m : ℤ) :
    (maps P (coneOf f)).X m ≃ₗ[Λ] ((maps P N).X m × (maps P M).X (m+1)) where
  toFun := actualCovariantConeSplit f m
  invFun := actualCovariantConeJoin f m
  left_inv z := by
    apply graded_ext
    intro X q t e x
    calc
      _ = ((z.val X q t ⟨e⟩ x).1,(z.val X q t ⟨e⟩ x).2) :=
        (actualCovariantConeJoin_at f (actualCovariantConeSplit f m z).1
          (actualCovariantConeSplit f m z).2 X e x).trans
          (congrArg₂ Prod.mk (actualCovariantConeSplit_first f z X e x)
            (actualCovariantConeSplit_second f z X e x))
      _ = _ := Prod.ext rfl rfl
  right_inv w := by
    obtain ⟨a,b⟩ := w
    apply Prod.ext
    · apply graded_ext
      intro X q t e x
      rw [actualCovariantConeSplit_first,actualCovariantConeJoin_at]
    · apply graded_ext
      intro X q t e x
      obtain ⟨rfl⟩ : m+q+1=t := by omega
      rw [actualCovariantConeSplit_second f _ X (rfl : m+q=m+q),actualCovariantConeJoin_at]
  map_add' := map_add _
  map_smul' := map_smul _

#print axioms actualCovariantConeGradedEquiv
end HigherReconstruction.DiagonalEnriched
