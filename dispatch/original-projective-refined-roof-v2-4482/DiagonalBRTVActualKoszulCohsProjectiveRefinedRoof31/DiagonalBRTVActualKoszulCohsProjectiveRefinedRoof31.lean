import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveObjectCover31
import HigherReconstruction.DiagonalBRTVActualKoszulSourceRoofCover31

/-! Refine the actual original q31 roofs at projective endpoints by
an actual forward quasi from a bounded termwise projective K object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

open DiagonalTower (Quasi)

theorem actualKoszulCohsProjective_refinedRoof31 (a : Affine F)
    {A B : actualKoszulFiniteProjectiveObj31 F}
    (x : (q31 F).obj A.val ⟶ (q31 F).obj B.val) :
    ∃ T : actualKoszulFiniteProjectiveObj31 F, ∃ s : T ⟶ A, ∃ g : T ⟶ B,
      actualKoszulCohsProjectiveQuasi31 F s ∧
      (q31 F).map (show T.val ⟶ A.val from s) ≫ x = (q31 F).map (show T.val ⟶ B.val from g) := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  obtain ⟨U,s,g,hs,_,eq⟩ := nativeKoszul_every_arrow_has_actual_source_roof31 x
  obtain ⟨T,hT,p,hp⟩ := actualBRTVCohsProjectiveCover31 a U
  let T' : actualKoszulFiniteProjectiveObj31 F := ⟨T,hT⟩
  let sp : T ⟶ A.val := p ≫ s
  let gp : T ⟶ B.val := p ≫ g
  have hsp : quasi31 F sp := (show Quasi s.val from hs).comp (show Quasi p.val from hp)
  let sp' : T' ⟶ A := show T'.val ⟶ A.val from sp
  let gp' : T' ⟶ B := show T'.val ⟶ B.val from gp
  refine ⟨T',sp',gp',hsp,?_⟩
  change (q31 F).map (p ≫ s) ≫ x = (q31 F).map (p ≫ g)
  simp only [Functor.map_comp,Category.assoc,eq]

#print axioms actualKoszulCohsProjective_refinedRoof31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
