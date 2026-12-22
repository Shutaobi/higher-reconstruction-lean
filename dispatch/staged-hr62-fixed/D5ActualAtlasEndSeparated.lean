import D5ActualAtlasEval
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Separatedness for endomorphisms of the actual module sheaf on an actual
two-open cover. The comparison is of restricted sheaf maps, not merely of
their values on the two top section modules. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}}

theorem actualSection_eq_of_twoOpenRestrictions
    (U V W : X.Opens) (hu : U ≤ W) (hv : V ≤ W) (cover : W ≤ U ⊔ V)
    (T : X.Modules) (x y : chartSections W T)
    (eqU : T.val.map (homOfLE hu).op x = T.val.map (homOfLE hu).op y)
    (eqV : T.val.map (homOfLE hv).op x = T.val.map (homOfLE hv).op y) :
    x = y := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨T.val.presheaf, T.isSheaf⟩
  exact F.eq_of_locally_eq₂ (homOfLE hu) (homOfLE hv) cover x y eqU eqV

theorem actualSheafEnd_ext_on_twoOpenCover (U V : X.Opens) (cover : U ⊔ V = ⊤)
    (T : X.Modules) (f g : T ⟶ T)
    (eqU : ∀ (W : X.Opens), W ≤ U → ∀ x : chartSections W T,
      evalLinear W T f x = evalLinear W T g x)
    (eqV : ∀ (W : X.Opens), W ≤ V → ∀ x : chartSections W T,
      evalLinear W T f x = evalLinear W T g x) :
    f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W'
  apply ConcreteCategory.hom_ext
  intro x
  let W : X.Opens := unop W'
  change evalLinear W T f x = evalLinear W T g x
  have hcov : W ≤ (W ⊓ U) ⊔ (W ⊓ V) := by
    rw [← inf_sup_left, cover, inf_top_eq]
  refine actualSection_eq_of_twoOpenRestrictions (W ⊓ U) (W ⊓ V) W
    inf_le_left inf_le_left hcov T _ _ ?_ ?_
  · rw [← evalLinear_restrict W (W ⊓ U) inf_le_left T f,
        ← evalLinear_restrict W (W ⊓ U) inf_le_left T g]
    exact eqU (W ⊓ U) inf_le_right _
  · rw [← evalLinear_restrict W (W ⊓ V) inf_le_left T f,
        ← evalLinear_restrict W (W ⊓ V) inf_le_left T g]
    exact eqV (W ⊓ V) inf_le_right _

#print axioms actualSection_eq_of_twoOpenRestrictions
#print axioms actualSheafEnd_ext_on_twoOpenCover

end HigherReconstruction.D5ActualAffine
end
