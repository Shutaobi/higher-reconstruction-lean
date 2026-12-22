import HigherReconstruction.HR67NativeStructureDirectImageFactorRestriction

/-! Ordinary composition of the same literal structure direct-image
factor maps. The setting uses actual structure modules and actual
factored arrows, without any acyclicity or derived construction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y Z T : Scheme.{u}} (g : Y ⟶ X) (h : Z ⟶ Y) (l : T ⟶ Z)
  (k : Z ⟶ X) (m : T ⟶ X)
  (hk : h ≫ g = k) (hm : l ≫ k = m) (total : (l ≫ h) ≫ g = m)

theorem nativeActualStructureDirectImageFactorMap_comp :
    nativeActualStructureDirectImageFactorMap g h k hk ≫
      nativeActualStructureDirectImageFactorMap k l m hm =
        nativeActualStructureDirectImageFactorMap g (l ≫ h) m total := by
  cases hk
  cases hm
  apply SheafOfModules.hom_ext
  ext W x
  let V := g ⁻¹ᵁ W.unop
  let O : T.Opens := l ⁻¹ᵁ (h ⁻¹ᵁ V)
  let p := nativeActualStructureDirectImageFactorMap g (l ≫ h) (l ≫ (h ≫ g)) total
  change (l.app (h ⁻¹ᵁ V)).hom ((h.app V).hom x) = (p.val.app W).hom x
  have read := nativeActualStructureDirectImageFactorMap_read
    g (l ≫ h) (l ≫ (h ≫ g)) total W.unop x
  change (p.val.app W).hom x =
    (T.presheaf.map (𝟙 (op O))).hom (((l ≫ h).app V).hom x) at read
  have untag : (T.presheaf.map (𝟙 (op O))).hom (((l ≫ h).app V).hom x) =
      ((l ≫ h).app V).hom x := by simp
  exact (read.trans untag).symm

#print axioms nativeActualStructureDirectImageFactorMap_comp
end HigherReconstruction.D5ActualAffine
end
