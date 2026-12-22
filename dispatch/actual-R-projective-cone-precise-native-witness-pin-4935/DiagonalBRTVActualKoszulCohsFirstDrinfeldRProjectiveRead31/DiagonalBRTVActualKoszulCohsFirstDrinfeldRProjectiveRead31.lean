import HigherReconstruction.DiagonalBRTVNativeKoszulPerfectProjectiveLabelWitness31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectLabelsExact31
import HigherReconstruction.DiagonalBRTVNativeKoszulRestrictedResolvedConeDerivedIso31
import HigherReconstruction.DiagonalBRTVOriginalOrdinaryArrowIsoTransport31

/-! Same native projective lifts and their actual R-to-K cone
comparison, now read along the specified first Drinfeld equivalence. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I}
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
set_option maxRecDepth 4300

abbrev actualKoszulCohsFirstDrinfeldProjectiveIn31 :
    actualKoszulFiniteProjectiveObj31 F ⥤ Table.OriginalHZeroObj31 Q₁.dg :=
  actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁

def actualKoszulCohsFirstDrinfeldNativeStrictFac31 :
    (actualKoszulCohsFirstDrinfeldProjectiveIn31 Q₁) ⋙
      (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁).functor ≅
      actualKoszulCohsStrictInclusion31 F ⋙ q31 F :=
  Functor.associator (actualKoszulCohsStrictToHZero31 F)
    (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁)
    (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁).functor ≪≫
  Functor.isoWhiskerLeft (actualKoszulCohsStrictToHZero31 F)
    (actualKoszulCohsFirstDrinfeldLiftIngressNativeFac31 Q₁ a h₁) ≪≫
  actualKoszulCohsHZeroToNativeStrictFac31 F

variable (s : Fibre k R F)

def actualKoszulCohsFirstDrinfeldRStrictFac31 :
    (actualKoszulCohsFirstDrinfeldProjectiveIn31 Q₁) ⋙
      (actualKoszulCohsFirstDrinfeldToREquiv31 s Q₁ a h₁).functor ≅
    (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙
      (nativeKoszulFirstDerivedEquivAffine31 s a).inverse :=
  (Functor.associator (actualKoszulCohsFirstDrinfeldProjectiveIn31 Q₁)
    (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁).functor
    (nativeKoszulFirstDerivedEquivAffine31 s a).inverse).symm ≪≫
  Functor.isoWhiskerRight (actualKoszulCohsFirstDrinfeldNativeStrictFac31 Q₁ a h₁)
    (nativeKoszulFirstDerivedEquivAffine31 s a).inverse

def nativeKoszulProjectiveLiftDerivedArrowIso31 {A B : KoszulBounded31 F} {f : A ⟶ B}
    (r : NativeKoszulProjectiveArrowLift31 f) :
    Arrow.mk ((q31 F).map r.arrow) ≅ Arrow.mk ((q31 F).map f) := by
  letI := q31_inverts r.p r.quasiP
  letI := q31_inverts r.q r.quasiQ
  refine Arrow.isoMk' _ _ (asIso ((q31 F).map r.p)) (asIso ((q31 F).map r.q)) ?_
  change (q31 F).map r.p ≫ (q31 F).map f = (q31 F).map r.arrow ≫ (q31 F).map r.q
  exact ((q31 F).map_comp _ _).symm.trans
    ((congrArg (fun u => (q31 F).map u) r.square.symm).trans ((q31 F).map_comp _ _))

def actualKoszulCohsFirstDrinfeldRProjectiveArrowIso31
    {A B : BoundedCoh R} (f : A ⟶ B) (r : NativeKoszulProjectiveArrowLift31 (nativeKoszulHom31 s f)) :
    Arrow.mk ((actualKoszulCohsFirstDrinfeldToREquiv31 s Q₁ a h₁).functor.map
      ((actualKoszulCohsFirstDrinfeldProjectiveIn31 Q₁).map
        (show r.left ⟶ r.right from r.arrow))) ≅ Arrow.mk ((qAc R).map f) := by
  let N := nativeKoszulFirstDerivedEquivAffine31 s a
  let e := originalArrowIsoOfNatIso31 (actualKoszulCohsFirstDrinfeldRStrictFac31 Q₁ a h₁ s)
    (show r.left ⟶ r.right from r.arrow)
  let e₀ := nativeKoszulProjectiveLiftDerivedArrowIso31 r
  have e₁ : Arrow.mk ((q31 F).map (nativeKoszulHom31 s f)) ≅ Arrow.mk (N.functor.map ((qAc R).map f)) :=
    eqToIso (congrArg (fun z => Arrow.mk z) (nativeKoszulDerived_map31 s f).symm)
  exact e ≪≫ originalMapArrowIso31 N.inverse (e₀ ≪≫ e₁) ≪≫
    originalArrowIsoOfNatIso31 N.unitIso.symm ((qAc R).map f)

def actualKoszulCohsFirstDrinfeldRProjectiveConeIso31
    {A B : BoundedCoh R} (f : A ⟶ B) (r : NativeKoszulProjectiveArrowLift31 (nativeKoszulHom31 s f)) :
    (actualKoszulCohsFirstDrinfeldToREquiv31 s Q₁ a h₁).functor.obj
        ((actualKoszulCohsFirstDrinfeldProjectiveIn31 Q₁).obj (nativeKoszulProjectiveArrowCone31 r)) ≅
      (qAc R).obj (chainCone31 f) := by
  let N := nativeKoszulFirstDerivedEquivAffine31 s a
  let j := (actualKoszulCohsFirstDrinfeldRStrictFac31 Q₁ a h₁ s).app (nativeKoszulProjectiveArrowCone31 r)
  let e := nativeKoszulRestrictedResolvedConeDerivedIso31 s f r
  let eb := eqToIso (nativeKoszulDerived_projectedObj31 s (chainCone31 f)).symm
  exact j ≪≫ N.inverse.mapIso (e ≪≫ eb) ≪≫ (N.unitIso.app ((qAc R).obj (chainCone31 f))).symm

#print axioms actualKoszulCohsFirstDrinfeldNativeStrictFac31
#print axioms actualKoszulCohsFirstDrinfeldRProjectiveArrowIso31
#print axioms actualKoszulCohsFirstDrinfeldRProjectiveConeIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
