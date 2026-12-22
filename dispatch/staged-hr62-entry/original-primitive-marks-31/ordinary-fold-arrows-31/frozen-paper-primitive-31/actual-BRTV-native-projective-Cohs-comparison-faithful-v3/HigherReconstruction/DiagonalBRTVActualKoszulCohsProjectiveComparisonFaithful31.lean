import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveOwnRoofAll31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveStrictFaithfulness31

/-! Same-source roofs plus actual strictly projective homotopies reflect
equality on *all* arrows of the bounded termwise projective comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
open DiagonalTower (Quasi)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualKoszulCohsProjectiveComparison_faithfulOnQ31 (a : Affine F)
    {A B : actualKoszulFiniteProjectiveObj31 F}
    (x y : (actualKoszulCohsProjectiveQ31 F).obj A ⟶ (actualKoszulCohsProjectiveQ31 F).obj B)
    (h : (actualKoszulCohsProjectiveComparison31 F).map x =
      (actualKoszulCohsProjectiveComparison31 F).map y) : x = y := by
  letI : IsNoetherianRing (P k I) := a.regular.noetherian
  obtain ⟨U,s,g,hs,_,ex⟩ := actualKoszulCohsProjective_everyArrow_roof31 a x
  obtain ⟨V,t,j,ht,htO,ey⟩ := actualKoszulCohsProjective_everyArrow_roof31 a y
  let P := nativeKoszulStrictPullback31 (show U.val ⟶ A.val from s) (show V.val ⟶ A.val from t)
  let l : P ⟶ U.val := nativeKoszulStrictPullback_left31 s t
  let r : P ⟶ V.val := nativeKoszulStrictPullback_right31 s t
  have hl : quasi31 F l := nativeKoszulStrictPullback_quasi31 s t htO ht
  obtain ⟨W,p,hp,_⟩ := actualKoszulCohsProjectiveOntoCover31 a P
  let l' : W ⟶ U := (show W.val ⟶ U.val from p≫l)
  let r' : W ⟶ V := (show W.val ⟶ V.val from p≫r)
  let d : W ⟶ A := l'≫s
  let γ : W ⟶ B := l'≫g
  let δ : W ⟶ B := r'≫j
  have eqd : d=r'≫t := by
    change (p≫l)≫(show U.val ⟶ A.val from s) = (p≫r)≫(show V.val ⟶ A.val from t)
    rw [Category.assoc,Category.assoc,nativeKoszulStrictPullback_comm31 s t]
  have hd : actualKoszulCohsProjectiveQuasi31 F d :=
    (show Quasi (show U.val ⟶ A.val from s).val from hs).comp ((show Quasi l.val from hl).comp hp)
  let Q := actualKoszulCohsProjectiveQ31 F
  let J := actualKoszulCohsProjectiveComparison31 F
  have hx : Q.map d ≫ x = Q.map γ := by
    change Q.map (l'≫s) ≫ x = Q.map (l'≫g)
    rw [Q.map_comp,Q.map_comp,Category.assoc,ex]
  have hy : Q.map d ≫ y = Q.map δ := by
    rw [eqd]
    change Q.map (r'≫t) ≫ y = Q.map (r'≫j)
    rw [Q.map_comp,Q.map_comp,Category.assoc,ey]
  have hJ : J.map (Q.map γ) = J.map (Q.map δ) := by
    rw [← hx,← hy,J.map_comp,J.map_comp,h]
  let e := eqToIso (actualKoszulCohsProjectiveComparison_fac31 F)
  let u (X : actualKoszulFiniteProjectiveObj31 F) : J.obj (Q.obj X) ≅ (q31 F).obj X.val := e.app X
  have natγ : J.map (Q.map γ) ≫ (u B).hom =
      (u W).hom ≫ (q31 F).map (show W.val ⟶ B.val from γ) := e.hom.naturality γ
  have natδ : J.map (Q.map δ) ≫ (u B).hom =
      (u W).hom ≫ (q31 F).map (show W.val ⟶ B.val from δ) := e.hom.naturality δ
  have hNative : (q31 F).map (show W.val ⟶ B.val from γ) =
      (q31 F).map (show W.val ⟶ B.val from δ) := by
    apply (cancel_epi (u W).hom).mp
    rw [← natγ,← natδ,hJ]
  letI : IsIso (Q.map d) := (actualKoszulCohsProjectiveQuasi31 F).Q_inverts d hd
  apply (cancel_epi (Q.map d)).mp
  rw [hx,hy]
  exact actualKoszulCohsProjectiveQ_reflect_strictEq31 a γ δ hNative

theorem actualKoszulCohsProjectiveComparison_faithful31 (a : Affine F)
    {X Y : actualKoszulCohsProjectiveDerived31 F} (x y : X ⟶ Y)
    (h : (actualKoszulCohsProjectiveComparison31 F).map x =
      (actualKoszulCohsProjectiveComparison31 F).map y) : x = y := by
  obtain ⟨A,rfl⟩ := (actualKoszulCohsProjectiveRoofObjs31 F).surjective X
  obtain ⟨B,rfl⟩ := (actualKoszulCohsProjectiveRoofObjs31 F).surjective Y
  exact actualKoszulCohsProjectiveComparison_faithfulOnQ31 a x y h

#print axioms actualKoszulCohsProjectiveComparison_faithfulOnQ31
#print axioms actualKoszulCohsProjectiveComparison_faithful31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
