import HigherReconstruction.DiagonalBRTVLiteralKoszulQAug31
import HigherReconstruction.DiagonalBRTVNativeKoszulSecondFunctor31

/-! Exact conjugation on the second actual K-localization for every
literal closed arrow, using its genuine ordinary cokernel map. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita BoundedCoh CategoryTheory
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} {Q T : Z2.Label F}
variable (s : Fibre k R F)
variable (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
set_option maxRecDepth 4600

theorem literalKoszulSecondCoker31 (a : Affine F) :
    (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x)) =
      (qKoszulPerf31 s).map (literalKoszulQAugIso31 s Q a).hom ≫
        (nativeKoszulAfterPerf31 s).map ((qPerf31 R).map ((qAc R).map (literalKoszulCokChainR31 s x))) ≫
          (qKoszulPerf31 s).map (literalKoszulQAugIso31 s T a).inv := by
  let P := qKoszulPerf31 s
  let f := literalKoszulCokChainR31 s x
  have h :
      P.map ((nativeKoszulDerived31 s).map ((qAc R).map f)) =
        (nativeKoszulAfterPerf31 s).map ((qPerf31 R).map ((qAc R).map f)) :=
    (qPerf_lift_map31 (nativeKoszulDerived31 s ⋙ P)
      (qKoszulPerf_inverts_native31 s) ((qAc R).map f)).symm
  calc
    _ = P.map ((literalKoszulQAugIso31 s Q a).hom ≫
      (nativeKoszulDerived31 s).map ((qAc R).map f) ≫ (literalKoszulQAugIso31 s T a).inv) :=
      congrArg (fun z => P.map z) (literalKoszulQAug_conjugation31 s x a)
    _ = _ := by rw [Functor.map_comp,Functor.map_comp,h]

#print axioms literalKoszulSecondCoker31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
