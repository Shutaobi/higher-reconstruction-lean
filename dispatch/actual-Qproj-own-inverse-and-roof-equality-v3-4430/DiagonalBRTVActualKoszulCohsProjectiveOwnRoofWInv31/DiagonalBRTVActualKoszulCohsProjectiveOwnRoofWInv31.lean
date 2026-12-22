import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveOwnRoofComp31

/-! Genuine surjective projective roofs for the native strict maps
and their formally inverted projective denominators. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
open DiagonalTower (Quasi Chain)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

omit [Fintype I] in
private theorem actualKoszulCohsProjectiveRoof_quasiId31 (A : actualKoszulFiniteProjectiveObj31 F) :
    actualKoszulCohsProjectiveQuasi31 F (𝟙 A) := by
  change Quasi (Chain.id A.val.base.cochain)
  constructor
  · intro n x hx
    refine ⟨x,hx,0,?_⟩
    change x + A.val.base.cochain.d n 0 = x
    rw [map_zero,add_zero]
  · intro _ _ _ hx
    exact hx

omit [Fintype I] in
theorem actualKoszulCohsProjectiveRoof_map31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    ActualKoszulCohsProjectiveRoofAt31 ((actualKoszulCohsProjectiveQ31 F).map f) := by
  refine ⟨A,𝟙 A,f,actualKoszulCohsProjectiveRoof_quasiId31 A,fun _ x => ⟨x,rfl⟩,?_⟩
  rw [CategoryTheory.Functor.map_id,Category.id_comp]

omit [Fintype I] in
theorem actualKoszulCohsProjectiveRoof_wInv31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (s : A ⟶ B) (hs : actualKoszulCohsProjectiveQuasi31 F s) :
    ActualKoszulCohsProjectiveRoofAt31 (Localization.Construction.wInv s hs) := by
  let W := actualBoundedKoszulDisk31 B.val
  let b := actualBoundedKoszulDiskProj31 B.val
  let T : actualKoszulFiniteProjectiveObj31 F := ⟨nativeKoszulProd31 A.val W,
    nativeKoszulProd_projectiveTerms31 A.property (actualBoundedKoszulDiskProjective31 B.val)⟩
  let i : A ⟶ T := nativeKoszulSurjReplacementIn31 A.val W
  let g : T ⟶ B := nativeKoszulSurjReplacement31 s b
  let p : T ⟶ A := nativeKoszulProd_fst31 A.val W
  have hw := actualBoundedKoszulDisk_acyclic31 B.val
  have hg : actualKoszulCohsProjectiveQuasi31 F g := nativeKoszulSurjReplacement_quasi31 s b hs hw
  have hp : actualKoszulCohsProjectiveQuasi31 F p := nativeKoszulProd_fst_quasi31 (A:=A.val) hw
  have hoi : i≫p = 𝟙 A := nativeKoszulSurjReplacementIn_fst31 (A:=A.val) (W:=W)
  have hos : i≫g = s := nativeKoszulSurjReplacementIn_map31 s b
  have honto := nativeKoszulSurjReplacement_onto31 s b (actualBoundedKoszulDiskProj_onto31 B.val)
  let Q := actualKoszulCohsProjectiveQ31 F
  let v := Localization.Construction.wInv s hs
  letI : IsIso (Q.map p) := (actualKoszulCohsProjectiveQuasi31 F).Q_inverts p hp
  have hi : Q.map i = inv (Q.map p) := by
    apply (cancel_mono (Q.map p)).mp
    rw [← Q.map_comp,hoi,Q.map_id,IsIso.inv_hom_id]
  have hQ : Q.map i ≫ Q.map g = Q.map s := by rw [← Q.map_comp,hos]
  have hv : Q.map s ≫ v = 𝟙 (Q.obj A) :=
    (Localization.Construction.wIso s hs).hom_inv_id
  refine ⟨T,g,p,hg,honto,?_⟩
  change Q.map g ≫ v = Q.map p
  calc
    Q.map g ≫ v = Q.map p ≫ (Q.map i ≫ Q.map g) ≫ v := by
      rw [hi,← Category.assoc,IsIso.hom_inv_id_assoc]
    _ = Q.map p := by rw [hQ,hv,Category.comp_id]

#print axioms actualKoszulCohsProjectiveRoof_map31
#print axioms actualKoszulCohsProjectiveRoof_wInv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
