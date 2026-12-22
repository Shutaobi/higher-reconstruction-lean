import D5ActualAtlasEndGlueNatural

/-! The glued morphism restricts to the two original module-sheaf arrows on
all smaller opens, and is the unique actual endomorphism with those readbacks. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

private theorem eval_eq_of_piece_readback {P W : X.Opens} {T : X.Modules}
    (h : W ≤ P) (localEnd : AtlasLocalEnd T P) (f : T ⟶ T) (x : chartSections W T)
    (readback : T.val.map (homOfLE (inf_le_left : W ⊓ P ≤ W)).op (evalLinear W T f x) =
      localEnd.on (W ⊓ P) inf_le_right (T.val.map (homOfLE (inf_le_left : W ⊓ P ≤ W)).op x)) :
    evalLinear W T f x = localEnd.on W h x := by
  have hcov : W ≤ (W ⊓ P) ⊔ (W ⊓ P) := (le_inf le_rfl h).trans le_sup_left
  have hr : T.val.map (homOfLE (inf_le_left : W ⊓ P ≤ W)).op (evalLinear W T f x) =
      T.val.map (homOfLE (inf_le_left : W ⊓ P ≤ W)).op (localEnd.on W h x) :=
    readback.trans (localEnd.natural W (W ⊓ P) inf_le_left h x)
  exact actualSection_eq_of_twoOpenRestrictions (W ⊓ P) (W ⊓ P) W inf_le_left inf_le_left
    hcov T _ _ hr hr

variable {U V : X.Opens} {T : X.Modules}
  (left : AtlasLocalEnd T U) (right : AtlasLocalEnd T V)
  (cover : U ⊔ V = ⊤) (agree : AtlasLocalEndsAgree left right)

theorem actualAtlasEnd_glued_restrict_left
    (W : X.Opens) (h : W ≤ U) (x : chartSections W T) :
    evalLinear W T (actualAtlasEnd_glued left right cover agree) x = left.on W h x := by
  apply eval_eq_of_piece_readback h left
  rw [actualAtlasEnd_glued_eval]
  exact (actualAtlasEnd_glueValue_spec left right cover agree W x).1

theorem actualAtlasEnd_glued_restrict_right
    (W : X.Opens) (h : W ≤ V) (x : chartSections W T) :
    evalLinear W T (actualAtlasEnd_glued left right cover agree) x = right.on W h x := by
  apply eval_eq_of_piece_readback h right
  rw [actualAtlasEnd_glued_eval]
  exact (actualAtlasEnd_glueValue_spec left right cover agree W x).2

include cover agree in
theorem actualAtlasEnd_existsUnique_sheafEnd :
    ∃! f : T ⟶ T,
      (∀ (W : X.Opens) (h : W ≤ U) (x : chartSections W T), evalLinear W T f x = left.on W h x) ∧
      (∀ (W : X.Opens) (h : W ≤ V) (x : chartSections W T), evalLinear W T f x = right.on W h x) := by
  refine ⟨actualAtlasEnd_glued left right cover agree,
    ⟨actualAtlasEnd_glued_restrict_left left right cover agree,
      actualAtlasEnd_glued_restrict_right left right cover agree⟩, ?_⟩
  intro f hf
  apply actualSheafEnd_ext_on_twoOpenCover U V cover T
  · intro W h x
    exact (hf.1 W h x).trans (actualAtlasEnd_glued_restrict_left left right cover agree W h x).symm
  · intro W h x
    exact (hf.2 W h x).trans (actualAtlasEnd_glued_restrict_right left right cover agree W h x).symm

#print axioms actualAtlasEnd_glued_restrict_left
#print axioms actualAtlasEnd_glued_restrict_right
#print axioms actualAtlasEnd_existsUnique_sheafEnd

end HigherReconstruction.D5ActualAffine
end
