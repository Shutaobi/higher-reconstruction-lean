import D5ActualMarkedUnitSplitRestriction
import D5ActualAtlasEndSeparated

/-! The arrows belong to the originally chosen sheaf and its literal O.
The two equations are checked by the actual evaluations on a cover.
No choice of a new splitting, projector, or line-bundle frame is made. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem originalUnitInclusion_restrict
    (j : nativeStructureModule X ⟶ T) (U W : X.Opens) (h : W ≤ U) :
    nativeActualSectionsRestriction U W h T (j.val.app (op U) (1 : chartRing U)) =
      j.val.app (op W) (1 : chartRing W) := by
  have e := (PresheafOfModules.naturality_apply j.val (homOfLE h).op (1 : chartRing U)).symm
  have h₁ : (nativeStructureModule X).val.map (homOfLE h).op (1 : chartRing U) =
      (1 : chartRing W) := PresheafOfModules.unit_map_one X.ringCatSheaf.val (homOfLE h).op
  rw [h₁] at e
  exact e

def actualMarkedUnitSplitAt_ofSameSheaf
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (mark : p ≫ j = e₀)
    (U : X.Opens) : ActualMarkedUnitSplitAt T e₀ U where
  inclusion := (j.val.app (op U)).hom
  projection := (p.val.app (op U)).hom
  retract := by
    apply LinearMap.ext
    intro a
    exact congrArg (fun f : nativeStructureModule X ⟶ nativeStructureModule X =>
      evalLinear U (nativeStructureModule X) f a) split
  marked := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun f : T ⟶ T => evalLinear U T f x) mark

theorem originalMarkedUnitSplit_of_actualLocalComposites
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (U V : X.Opens) (cover : U ⊔ V = ⊤)
    (read : ∀ W : X.Opens, (W ≤ U ∨ W ≤ V) →
      (∀ a : chartRing W, p.val.app (op W) (j.val.app (op W) a) = a) ∧
      (∀ x : chartSections W T, j.val.app (op W) (p.val.app (op W) x) = evalLinear W T e₀ x)) :
    j ≫ p = 𝟙 (nativeStructureModule X) ∧ p ≫ j = e₀ := by
  constructor
  · apply actualSheafEnd_ext_on_twoOpenCover U V cover (nativeStructureModule X)
    · intro W h a
      exact (read W (Or.inl h)).1 a
    · intro W h a
      exact (read W (Or.inr h)).1 a
  · apply actualSheafEnd_ext_on_twoOpenCover U V cover T
    · intro W h x
      exact (read W (Or.inl h)).2 x
    · intro W h x
      exact (read W (Or.inr h)).2 x

#print axioms originalUnitInclusion_restrict
#print axioms actualMarkedUnitSplitAt_ofSameSheaf
#print axioms originalMarkedUnitSplit_of_actualLocalComposites

end HigherReconstruction.D5ActualAffine
end
