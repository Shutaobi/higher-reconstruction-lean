import D5ActualUnitInclusionFromGlobalSection

/-! The sheaf morphism determined by a true global section reads on
every local scalar as that scalar times the actual section restriction.
The top restriction is literally the same section. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualGlobalSectionRestriction_id
    (T : X.Modules) (x : chartSections (⊤ : X.Opens) T) :
    nativeActualSectionsRestriction (⊤ : X.Opens) ⊤ le_top T x = x := by
  change T.val.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op x = x
  have h : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : X.Opens)) :=
    Subsingleton.elim _ _
  simp only [h, T.val.presheaf.map_id, ConcreteCategory.id_apply]

theorem nativeActualUnitInclusionOfSection_app_scalar
    (T : X.Modules) (x : chartSections (⊤ : X.Opens) T) (W : X.Opens) (r : chartRing W) :
    (nativeActualUnitInclusionOfSection T x).val.app (op W) r =
      r • nativeActualSectionsRestriction (⊤ : X.Opens) W le_top T x := by
  let j := (nativeActualUnitInclusionOfSection T x).val.app (op W)
  have hm := j.hom.map_smul r (1 : chartRing W)
  change j (r * (1 : chartRing W)) = r • j (1 : chartRing W) at hm
  rw [mul_one] at hm
  rw [hm, nativeActualUnitInclusionOfSection_reads]

#print axioms nativeActualGlobalSectionRestriction_id
#print axioms nativeActualUnitInclusionOfSection_app_scalar
end HigherReconstruction.D5ActualAffine
end
