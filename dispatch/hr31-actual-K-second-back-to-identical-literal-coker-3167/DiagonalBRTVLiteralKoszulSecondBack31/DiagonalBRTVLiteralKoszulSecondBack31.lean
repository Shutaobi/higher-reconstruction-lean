import HigherReconstruction.DiagonalBRTVLiteralKoszulSecondAugment31
import HigherReconstruction.DiagonalBRTVNativeKoszulSecondEquivalence31

/-! Undo the actual R→K restriction on the exact literal two-term
object and its matrix arrow. The two endpoint isomorphisms are the
genuine quotient of the augmentation δ₁→coker δ₁ followed by the unit of
that same restriction equivalence, not independent choices. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxRecDepth 4300

def literalKoszulSecondBackAugIso31 (hFirst : (nativeKoszulDerived31 s).IsEquivalence)
    (Q : Z2.Label F) (a : Affine F) :
    (nativeKoszulAfterPerf_equiv_of_first31 s hFirst).inverse.obj (literalSecondK31 s Q) ≅
        literalCokerSecondR31 s Q :=
  let E := nativeKoszulAfterPerf_equiv_of_first31 s hFirst
  E.inverse.mapIso (literalKSecondAugIso31 s Q a) ≪≫
    E.unitIso.symm.app (literalCokerSecondR31 s Q)

theorem literalKoszulSecondBackAug_naturality31
    (hFirst : (nativeKoszulDerived31 s).IsEquivalence) (a : Affine F)
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0) :
    (nativeKoszulAfterPerf_equiv_of_first31 s hFirst).inverse.map
        ((qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x))) ≫
      (literalKoszulSecondBackAugIso31 s hFirst T a).hom =
    (literalKoszulSecondBackAugIso31 s hFirst Q a).hom ≫
      (qPerf31 R).map ((qAc R).map (literalKoszulCokChainR31 s x)) := by
  let E := nativeKoszulAfterPerf_equiv_of_first31 s hFirst
  let g := (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (literalKoszulStrictHom31 x))
  let f := (qPerf31 R).map ((qAc R).map (literalKoszulCokChainR31 s x))
  let dQ := (literalKSecondAugIso31 s Q a).hom
  let dT := (literalKSecondAugIso31 s T a).hom
  let uQ := E.unitIso.inv.app (literalCokerSecondR31 s Q)
  let uT := E.unitIso.inv.app (literalCokerSecondR31 s T)
  have h : g ≫ dT = dQ ≫ E.functor.map f := literalKSecondAug_naturality31 s a x
  have hu : E.inverse.map (E.functor.map f) ≫ uT = uQ ≫ f := E.unitIso.inv.naturality f
  change E.inverse.map g ≫ (E.inverse.map dT ≫ uT) =
    (E.inverse.map dQ ≫ uQ) ≫ f
  calc
    _ = (E.inverse.map g ≫ E.inverse.map dT) ≫ uT := (Category.assoc _ _ _).symm
    _ = (E.inverse.map dQ ≫ E.inverse.map (E.functor.map f)) ≫ uT := by
      rw [← E.inverse.map_comp, h, E.inverse.map_comp]
    _ = E.inverse.map dQ ≫ (E.inverse.map (E.functor.map f) ≫ uT) := Category.assoc _ _ _
    _ = E.inverse.map dQ ≫ (uQ ≫ f) :=
      congrArg (fun v => E.inverse.map dQ ≫ v) hu
    _ = _ := (Category.assoc _ _ _).symm

#print axioms literalKoszulSecondBackAugIso31
#print axioms literalKoszulSecondBackAug_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
