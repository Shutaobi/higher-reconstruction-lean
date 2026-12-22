import HigherReconstruction.DiagonalBRTVNativeKoszulProjectiveArrowFoldIsIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFoldOnKStrict31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroStrictReadFacade31

/-! Use the original on-K natural isomorphism on the resolved arrow,
and the two actual vertical quasi maps, to invert the unresolved arrow
in the same already constructed first-quotient Fold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4300

private abbrev foldSecondLiftLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => foldSecondLiftLiteralTable31 F

theorem nativeKoszul_onKFoldMapIsIso_of_projectiveLift31 (a : Affine F)
    {A B : KoszulBounded31 F} {f : A ⟶ B} (r : NativeKoszulProjectiveArrowLift31 f)
    (h : (ℒ).ident (actualCohsFoldLabel31 (nativeKoszulProjectiveArrowCone31 r)) = 0) :
    IsIso ((actualKoszulCohsDerivedFoldOnK31 a).map ((q31 F).map f)) := by
  let H := actualKoszulCohsDerivedFoldOnK31 a
  let V := q31 F ⋙ H
  letI : IsIso ((q31 F).map r.p) := q31_inverts r.p r.quasiP
  letI : IsIso ((q31 F).map r.q) := q31_inverts r.q r.quasiQ
  letI : IsIso (V.map r.p) := show IsIso (H.map ((q31 F).map r.p)) from inferInstance
  letI : IsIso (V.map r.q) := show IsIso (H.map ((q31 F).map r.q)) from inferInstance
  let P := (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ H
  let S := actualKoszulCohsStrictFold31 F
  let g : r.left ⟶ r.right := r.arrow
  let η : P ≅ S := actualKoszulCohsDerivedFoldOnK_strict31 a
  have hg : IsIso (S.map g) := nativeKoszulProjectiveArrowLift_literalFoldIsIso31 r h
  have hP : IsIso (P.map g) := Table.strictRead_isIso_of_natIso31 (P:=P) (Q:=S) η g hg
  letI : IsIso (V.map r.arrow) := hP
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

#print axioms nativeKoszul_onKFoldMapIsIso_of_projectiveLift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
