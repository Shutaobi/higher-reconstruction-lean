import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveCylinder31
import HigherReconstruction.DiagonalBRTVActualBRTVCohsProjectiveCover31
import HigherReconstruction.DiagonalBRTVActualKoszulRightRead31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyWhisker31

/-! Original q31 equality of two strict projective images is reflected
by the projective localization itself, using the actual homotopy
criterion and refining its denominator within the strict subcategory. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
open DiagonalTower (Quasi)
universe u
variable {k I : Type u} [Field k] {F : P k I}

variable [Fintype I]

theorem actualKoszulCohsProjectiveQ_reflect_strictEq31 (a : Affine F)
    {A B : actualKoszulFiniteProjectiveObj31 F} (f g : A ⟶ B)
    (e : (q31 F).map (show A.val ⟶ B.val from f) = (q31 F).map (show A.val ⟶ B.val from g)) :
    (actualKoszulCohsProjectiveQ31 F).map f = (actualKoszulCohsProjectiveQ31 F).map g := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  obtain ⟨U,t,ht,h⟩ := (nativeKoszul_q31_map_eq_iff_preHomotopy31 F
    (show A.val ⟶ B.val from f) (show A.val ⟶ B.val from g)).mp e
  obtain ⟨T,hT,p,hp⟩ := actualBRTVCohsProjectiveCover31 a U
  let T' : actualKoszulFiniteProjectiveObj31 F := ⟨T,hT⟩
  let s : T' ⟶ A := (show T ⟶ A.val from p≫t)
  have hs : actualKoszulCohsProjectiveQuasi31 F s := (show Quasi t.val from ht).comp hp
  let Q := actualKoszulCohsProjectiveQ31 F
  letI : IsIso (Q.map s) := (actualKoszulCohsProjectiveQuasi31 F).Q_inverts s hs
  apply (cancel_epi (Q.map s)).mp
  rw [← Q.map_comp,← Q.map_comp]
  apply actualKoszulCohsProjectiveQ_homotopic31
  change nativeKoszulHomotopyRel31 F ((p≫t)≫f) ((p≫t)≫g)
  rw [Category.assoc,Category.assoc]
  exact nativeKoszulHomotopy_compLeft31 p h

#print axioms actualKoszulCohsProjectiveQ_reflect_strictEq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
