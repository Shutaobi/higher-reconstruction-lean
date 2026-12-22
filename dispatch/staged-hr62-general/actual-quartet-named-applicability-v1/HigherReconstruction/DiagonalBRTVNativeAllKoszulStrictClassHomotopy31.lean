import HigherReconstruction.DiagonalBRTVNativeAllKoszulClosedRepresentatives31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroStrictHomotopy31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyQuotient31

/-! A true class equality in the original all-K table is an actual strict
K-linear homotopy, before applying the designated first localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
open DiagonalClasses (cls cls_eq)
open DiagonalEnriched (boundary_at)

theorem nativeAllKoszulStrictClass_homotopy31 {A B : KoszulBounded31 F}
    (f g : A ⟶ B)
    (h : Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f) =
      Table.degreeZero (nativeAllKoszulSourceStrictCycle31 g)) :
    nativeKoszulHomotopyRel31 F f g := by
  let D := actualCohsKLinearComplex31 A B
  let u := nativeAllKoszulSourceStrictCycle31 f
  let v := nativeAllKoszulSourceStrictCycle31 g
  let w : D.X ((-1:ℤ)+1) := u.val-v.val
  have hc : cls D 0 u = cls D 0 v := h
  obtain ⟨t,ht⟩ := (boundary_at (D:=D) (n:=(-1:ℤ)) w).mp ((cls_eq u v).mp hc)
  have hd := congrArg (fun z : D.X 0 => z.val) ht
  change delta (-1) t.val = u.val.val-v.val.val at hd
  refine ⟨t.val,?_,fun i x => actualKoszulCohsMinusOne_anti31 t i x⟩
  intro i x
  exact LinearMap.congr_fun (congrFun hd i) x

theorem nativeAllKoszulStrictClass_q31_eq31 {A B : KoszulBounded31 F}
    (f g : A ⟶ B)
    (h : Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f) =
      Table.degreeZero (nativeAllKoszulSourceStrictCycle31 g)) :
    (q31 F).map f = (q31 F).map g :=
  nativeKoszul_q31_respects_homotopy31 F (nativeAllKoszulStrictClass_homotopy31 f g h)

#print axioms nativeAllKoszulStrictClass_homotopy31
#print axioms nativeAllKoszulStrictClass_q31_eq31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
