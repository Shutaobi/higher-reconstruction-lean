import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveOntoCover31
import HigherReconstruction.DiagonalBRTVActualKoszulSourceRoof31

/-! Roofs *in* the projective localization, not roofs downstairs whose
equality would be circular. Compose using an actual surjective
pullback followed by a true projective onto cover. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
open DiagonalTower (Quasi Chain)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def ActualKoszulCohsProjectiveRoofAt31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (x : (actualKoszulCohsProjectiveQ31 F).obj A ⟶ (actualKoszulCohsProjectiveQ31 F).obj B) : Prop :=
  ∃ T : actualKoszulFiniteProjectiveObj31 F, ∃ s : T ⟶ A, ∃ g : T ⟶ B,
    actualKoszulCohsProjectiveQuasi31 F s ∧
      (∀ i, Function.Surjective ((show T.val ⟶ A.val from s).val.app i)) ∧
      (actualKoszulCohsProjectiveQ31 F).map s ≫ x = (actualKoszulCohsProjectiveQ31 F).map g

theorem actualKoszulCohsProjectiveRoofAt_comp31 (a : Affine F)
    {A B C : actualKoszulFiniteProjectiveObj31 F}
    (x : (actualKoszulCohsProjectiveQ31 F).obj A ⟶ (actualKoszulCohsProjectiveQ31 F).obj B)
    (y : (actualKoszulCohsProjectiveQ31 F).obj B ⟶ (actualKoszulCohsProjectiveQ31 F).obj C)
    (hx : ActualKoszulCohsProjectiveRoofAt31 x) (hy : ActualKoszulCohsProjectiveRoofAt31 y) :
    ActualKoszulCohsProjectiveRoofAt31 (x≫y) := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  obtain ⟨U,s,g,hs,hsO,ex⟩ := hx
  obtain ⟨V,t,j,ht,htO,ey⟩ := hy
  let P := nativeKoszulStrictPullback31 (show U.val ⟶ B.val from g) (show V.val ⟶ B.val from t)
  let l : P ⟶ U.val := nativeKoszulStrictPullback_left31 g t
  let r : P ⟶ V.val := nativeKoszulStrictPullback_right31 g t
  have hl : quasi31 F l := nativeKoszulStrictPullback_quasi31 g t htO ht
  have hlO (i : ℤ) : Function.Surjective (l.val.app i) := nativeKoszulStrictPullback_surj31 g t htO i
  obtain ⟨T,p,hp,hpO⟩ := actualKoszulCohsProjectiveOntoCover31 a P
  let l' : T ⟶ U := (show T.val ⟶ U.val from p≫l)
  let r' : T ⟶ V := (show T.val ⟶ V.val from p≫r)
  have hlt : quasi31 F (show T.val ⟶ U.val from l') := (show Quasi l.val from hl).comp hp
  have hls : actualKoszulCohsProjectiveQuasi31 F (l'≫s) :=
    (show Quasi (show U.val ⟶ A.val from s).val from hs).comp hlt
  have hlsO (i : ℤ) : Function.Surjective ((show T.val ⟶ A.val from l'≫s).val.app i) :=
    (hsO i).comp ((hlO i).comp (hpO i))
  let Q := actualKoszulCohsProjectiveQ31 F
  have he : l'≫g = r'≫t := by
    change (p≫l)≫(show U.val ⟶ B.val from g) = (p≫r)≫(show V.val ⟶ B.val from t)
    rw [Category.assoc,Category.assoc,nativeKoszulStrictPullback_comm31 g t]
  have hQ : Q.map l' ≫ Q.map g = Q.map r' ≫ Q.map t := by
    rw [← Q.map_comp,← Q.map_comp,he]
  refine ⟨T,l'≫s,r'≫j,hls,hlsO,?_⟩
  calc
    Q.map (l'≫s) ≫ (x≫y) = Q.map l' ≫ (Q.map s ≫ x) ≫ y := by
      simp only [Functor.map_comp,Category.assoc]
    _ = (Q.map l' ≫ Q.map g) ≫ y := by rw [ex,Category.assoc]
    _ = Q.map r' ≫ Q.map t ≫ y := by rw [hQ,Category.assoc]
    _ = Q.map (r'≫j) := by rw [ey,Functor.map_comp]

#print axioms actualKoszulCohsProjectiveRoofAt_comp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
