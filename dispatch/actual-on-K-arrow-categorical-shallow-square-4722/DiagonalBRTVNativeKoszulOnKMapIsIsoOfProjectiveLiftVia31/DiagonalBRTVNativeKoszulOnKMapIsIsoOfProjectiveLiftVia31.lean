import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveArrowLift31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroStrictReadFacade31

/-! Invert the same raw arrow under an arbitrary fixed output functor
once its actual resolved arrow becomes invertible. This is a
commuting-square argument in a fixed category, not a new model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u v w
variable {k I : Type u} [Field k] {F : P k I}
variable {D : Type v} [CategoryTheory.Category.{w} D]
set_option maxRecDepth 4300

theorem nativeKoszul_onKMapIsIso_of_projectiveLiftVia31
    (H : KoszulBounded31.derived31 F ⥤ D) (S : actualKoszulFiniteProjectiveObj31 F ⥤ D)
    (η : (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ H ≅ S)
    {A B : KoszulBounded31 F} {f : A ⟶ B} (r : NativeKoszulProjectiveArrowLift31 f)
    (h : IsIso (S.map (show r.left ⟶ r.right from r.arrow))) :
    IsIso (H.map ((q31 F).map f)) := by
  let V := q31 F ⋙ H
  let P := (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ H
  let g : r.left ⟶ r.right := r.arrow
  letI : IsIso ((q31 F).map r.p) := q31_inverts r.p r.quasiP
  letI : IsIso ((q31 F).map r.q) := q31_inverts r.q r.quasiQ
  letI : IsIso (V.map r.p) := show IsIso (H.map ((q31 F).map r.p)) from inferInstance
  letI : IsIso (V.map r.q) := show IsIso (H.map ((q31 F).map r.q)) from inferInstance
  have hg : IsIso (P.map g) :=
    Table.strictRead_isIso_of_natIso31 (P:=P) (Q:=S) η g h
  letI : IsIso (V.map r.arrow) := hg
  have he : V.map (r.arrow ≫ r.q) = V.map (r.p ≫ f) :=
    congrArg (fun g : r.left.val ⟶ B => V.map g) r.square
  rw [Functor.map_comp,Functor.map_comp] at he
  change IsIso (V.map f)
  have hEq : V.map f = inv (V.map r.p) ≫ V.map r.arrow ≫ V.map r.q := by
    calc
      V.map f = inv (V.map r.p) ≫ (V.map r.p ≫ V.map f) := by
        rw [← Category.assoc,IsIso.inv_hom_id,Category.id_comp]
      _ = _ := congrArg (fun g => inv (V.map r.p) ≫ g) he.symm
  rw [hEq]
  infer_instance

#print axioms nativeKoszul_onKMapIsIso_of_projectiveLiftVia31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
