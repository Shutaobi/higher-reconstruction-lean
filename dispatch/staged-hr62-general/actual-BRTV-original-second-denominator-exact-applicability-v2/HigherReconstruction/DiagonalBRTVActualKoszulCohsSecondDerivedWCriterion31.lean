import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldLiftNativeComparison31
import HigherReconstruction.DiagonalBRTVActualKoszulDerivedAffine31
import HigherReconstruction.DiagonalBRTVNativeKoszulSecondEquivalence31
import HigherReconstruction.DiagonalBRTVNativeDerivedConeVerdier31

/-! Identify the pulled-back second localization predicate on the
very same first Q₁ ordinary category with the actual R-derived
perfect-cone predicate. This does not assign a localization law
to an arbitrary free-model interface. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
set_option maxRecDepth 4300

def nativeKoszulFirstDerivedEquivAffine31 : FirstDerived R ≌ derived31 F := by
  letI := nativeKoszulDerived_isEquivalence_affine31 s a
  exact (nativeKoszulDerived31 s).asEquivalence

def actualKoszulCohsFirstDrinfeldToREquiv31 : Table.OriginalHZeroObj31 Q₁.dg ≌ FirstDerived R :=
  (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁).trans
    (nativeKoszulFirstDerivedEquivAffine31 s a).symm

theorem actualKoszulCohsSecondDrinfeldNativeW_eq_cone31 :
    actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁ =
      (nativeDerivedPerfectConeDenom31 R).inverseImage
        (actualKoszulCohsFirstDrinfeldToREquiv31 s Q₁ a h₁).functor := by
  let N := nativeKoszulFirstDerivedEquivAffine31 s a
  let E := actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q₁ a h₁
  let W := perfectConeDerived31 R
  letI : W.RespectsIso := MorphismProperty.map_respectsIso (perfectCone31 R) (qAc R)
  have eN : W.map N.functor = W.inverseImage N.inverse :=
    (W.inverseImage_equivalence_inverse_eq_map_functor N.symm).symm
  have eF : W.map N.functor = nativeKoszulPerfectConeFamily31 s :=
    nativeKoszulPerfectCone_map_first31 s
  calc
    _ = (W.map N.functor).inverseImage E.functor :=
      congrArg (fun P : MorphismProperty (derived31 F) => P.inverseImage E.functor) eF.symm
    _ = (W.inverseImage N.inverse).inverseImage E.functor :=
      congrArg (fun P : MorphismProperty (derived31 F) => P.inverseImage E.functor) eN
    _ = W.inverseImage (E.functor ⋙ N.inverse) := rfl
    _ = _ :=
      congrArg (fun P : MorphismProperty (FirstDerived R) => P.inverseImage (E.functor ⋙ N.inverse))
        (nativeDerivedPerfectConeDenom_agrees31 R).symm

#print axioms actualKoszulCohsFirstDrinfeldToREquiv31
#print axioms actualKoszulCohsSecondDrinfeldNativeW_eq_cone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
