import D5ActualTwoOpenInverseToLiteralGluing

/-! A specified overlap plus a true two-open cover identifies the literal
two-chart gluing, with both original chart arrows preserved. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable {W L R X : Scheme.{u}} (f : W ⟶ L) (g : W ⟶ R)
  [IsOpenImmersion f] [IsOpenImmersion g] (j : L ⟶ X) (k : R ⟶ X)
  [IsOpenImmersion j] [IsOpenImmersion k]
  (cov : ∀ x : X, ∃ (b : Bool) (y : side L R b), (actualTwoOpenLeg j k b).base y = x)
  (h : IsPullback f g j k)

omit [IsOpenImmersion j] [IsOpenImmersion k] in
private theorem actualTwoOpenFromGluing_read (b : Bool) :
    includeChart f g b ≫ descend f g j k h.w = actualTwoOpenLeg j k b := by
  cases b
  · exact descend_left f g j k h.w
  · exact descend_right f g j k h.w

def actualTwoOpenGluingIso : glued f g ≅ X where
  hom := descend f g j k h.w
  inv := actualTwoOpenIntoGluing f g j k cov h
  hom_inv_id := by
    let l := includeChart f g false
    let r := includeChart f g true
    letI : IsOpenImmersion l := includeChart_open f g false
    letI : IsOpenImmersion r := includeChart_open f g true
    have hb (b : Bool) : actualTwoOpenLeg l r b = includeChart f g b := by
      cases b <;> rfl
    let c : ∀ x : glued f g, ∃ (b : Bool) (y : side L R b), (actualTwoOpenLeg l r b).base y = x := by
      intro x
      obtain ⟨b, y, hy⟩ := charts_cover f g x
      exact ⟨b, y, (congrArg (fun m => m.base y) (hb b)).trans hy⟩
    apply (actualTwoOpenCover l r c).hom_ext
    intro b
    change actualTwoOpenLeg l r b ≫ (descend f g j k h.w ≫ actualTwoOpenIntoGluing f g j k cov h) =
      actualTwoOpenLeg l r b ≫ 𝟙 _
    rw [hb b, ← Category.assoc, actualTwoOpenFromGluing_read f g j k h b,
      actualTwoOpenIntoGluing_read f g j k cov h b, Category.comp_id]
  inv_hom_id := by
    apply (actualTwoOpenCover j k cov).hom_ext
    intro b
    change actualTwoOpenLeg j k b ≫ (actualTwoOpenIntoGluing f g j k cov h ≫ descend f g j k h.w) =
      actualTwoOpenLeg j k b ≫ 𝟙 _
    rw [← Category.assoc, actualTwoOpenIntoGluing_read f g j k cov h b,
      actualTwoOpenFromGluing_read f g j k h b, Category.comp_id]

theorem actualTwoOpenGluingIso_read (b : Bool) :
    includeChart f g b ≫ (actualTwoOpenGluingIso f g j k cov h).hom = actualTwoOpenLeg j k b :=
  actualTwoOpenFromGluing_read f g j k h b

#print axioms actualTwoOpenGluingIso
#print axioms actualTwoOpenGluingIso_read
end AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
end
