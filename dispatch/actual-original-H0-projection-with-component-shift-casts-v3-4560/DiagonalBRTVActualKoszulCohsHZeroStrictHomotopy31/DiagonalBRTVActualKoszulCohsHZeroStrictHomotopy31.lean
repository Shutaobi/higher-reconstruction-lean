import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveCylinder31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31

/-! A boundary between actual strict cycles is an original anti-epsilon native homotopy, so it is killed by the exact projective localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

open DiagonalClasses (cls cls_eq)
open DiagonalEnriched (boundary_at)

private theorem cohsCastComponent_inj31 (B : BoundedCoh (P k I)) {i j : ℤ} (e : i = j) :
    Function.Injective (castComponent B e) := by
  cases e
  intro x y h
  exact h

theorem actualKoszulCohsMinusOne_anti31 {A B : KoszulBounded31 F}
    (w : (actualCohsKLinearComplex31 A B).X (-1)) (i : ℤ) (x : A.base.cochain.X i) :
    w.val (target i (-1)) (A.action.h i x) = -B.action.h (target i (-1)) (w.val i x) := by
  have hw := (actualKoszulCohsHom_mem31 A B (-1) w.val).mp w.property
  rw [actualRegrade_self31,show degreeSign (P k I) (-1) = (-1 : P k I) by
    simp [degreeSign],neg_one_smul] at hw
  have h := LinearMap.congr_fun (congrFun hw i) x
  change (compose w.val A.action.h i) x = (-(compose B.action.h w.val i)) x at h
  rw [LinearMap.neg_apply] at h
  simp only [compose_eval] at h
  let e := compDegree i (-1) (-1)
  exact cohsCastComponent_inj31 B.base e
    (h.trans ((castComponent B.base e).map_neg _).symm)

theorem actualKoszulCohsHZero_strictClassHomotopy31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (f g : A ⟶ B)
    (h : Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f) =
      Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) g)) :
    nativeKoszulHomotopyRel31 F f g := by
  let D := actualCohsKLinearComplex31 A.val B.val
  let u := actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f
  let v := actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) g
  let w : D.X ((-1:ℤ)+1) := u.val-v.val
  have hc : cls D 0 u = cls D 0 v := h
  obtain ⟨t,ht⟩ := (boundary_at (D:=D) (n:=(-1:ℤ)) w).mp ((cls_eq u v).mp hc)
  have hd := congrArg (fun z : D.X 0 => z.val) ht
  change delta (-1) t.val = u.val.val-v.val.val at hd
  refine ⟨t.val,?_,fun i x => actualKoszulCohsMinusOne_anti31 t i x⟩
  intro i x
  exact LinearMap.congr_fun (congrFun hd i) x

theorem actualKoszulCohsHZero_strictClassQEquality31 {A B : actualKoszulFiniteProjectiveObj31 F}
    (f g : A ⟶ B)
    (h : Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f) =
      Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) g)) :
    (actualKoszulCohsProjectiveQ31 F).map f = (actualKoszulCohsProjectiveQ31 F).map g :=
  actualKoszulCohsProjectiveQ_homotopic31 f g (actualKoszulCohsHZero_strictClassHomotopy31 f g h)

#print axioms actualKoszulCohsMinusOne_anti31
#print axioms actualKoszulCohsHZero_strictClassHomotopy31
#print axioms actualKoszulCohsHZero_strictClassQEquality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
