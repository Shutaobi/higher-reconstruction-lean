import HigherReconstruction.DiagonalDiagramSections
import HigherReconstruction.DiagonalDiagramCanonical

/-!
# Derived Hom from the telescope

With the actual right module structure, the coproduct shift maps
become the inverse-system shift by literal precomposition. The result
also verifies the formula for the comparison map itself.
-/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}
open DiagonalCech
namespace Diagram
variable (D : Diagram M)

variable (J : ModuleR Q)

theorem sections_square (n : ℤ) (z : (maps D.coproduct J).X n) :
    (D.inverse J).oneSub.app n ((D.sections J).app n z) =
      (D.sections J).app n ((before D.difference J).app n z) := by
  funext i
  rw [Tower.oneSub_eq]
  apply graded_ext
  intro X q t e x
  change ((D.sections J).app n z i).val X q t ⟨e⟩ x -
      ((D.sections J).app n z (i+1)).val X q t ⟨e⟩ (((D.up i).atObj X).app q x) = _
  rw [sections_apply,sections_apply,sections_apply,before_apply,difference_ins,map_sub]

def fiberSections : Chain (fiber (before D.difference J)) (D.inverse J).holim :=
  fiberMap (D.sections J) _ _ (D.sections_square J)

theorem fiberSections_quasi : Quasi (D.fiberSections J) :=
  fiberMap_quasi (DiagonalTriangle.bij_quasi _ _ (D.sections_bij J)) (D.sections_square J)

theorem fiberSections_formula (n : ℤ) (z : (maps M J).X (n+1)) :
    ((D.fiberSections J).comp (D.intoMaps J)).app n z =
      (D.restriction J).toHolim.app n z := by
  apply Prod.ext
  · change (D.sections J).app (n+1) ((before D.restrictSum J).app (n+1) z) =
      (D.restriction J).product.app (n+1) z
    funext i
    apply graded_ext
    intro X q t e x
    rw [sections_apply,before_apply]
    exact congrArg (z.val X q t ⟨e⟩) (D.leg_ins X q i x)
  · exact map_zero ((D.sections J).app n)

end Diagram

theorem rhomHocolim (Q : Source.{u,v,0} Λ) : RHomHocolim Q := by
  intro M J D hj h
  exact ((D.fiberSections_quasi J).comp (D.intoMaps_quasi J hj h)).congr
    (D.fiberSections_formula J)

#print axioms Diagram.sections_square
#print axioms Diagram.fiberSections_formula
#print axioms rhomHocolim
end
end HigherReconstruction.DiagonalEnriched
