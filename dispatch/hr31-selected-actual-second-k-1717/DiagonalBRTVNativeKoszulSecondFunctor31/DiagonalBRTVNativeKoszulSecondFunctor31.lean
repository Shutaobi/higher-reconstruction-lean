import HigherReconstruction.DiagonalBRTVNativeKoszulDerivedFunctor31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The genuine second localization of the K-stage at the images of the
original R-perfect-cone arrows. R-perfect is not replaced by P-perfect.
No identification with all possible perfect arrows in the K-derived
category, or with the separately chosen S model, is claimed here. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def nativeKoszulPerfectConeFamily31 : MorphismProperty (KoszulBounded31.derived31 F) :=
  (perfectCone31 R).map (qAc R ⋙ nativeKoszulDerived31 s)

abbrev nativeKoszulSecondDerived31 := (nativeKoszulPerfectConeFamily31 s).Localization

abbrev qKoszulPerf31 : KoszulBounded31.derived31 F ⥤ nativeKoszulSecondDerived31 s :=
  (nativeKoszulPerfectConeFamily31 s).Q

theorem qKoszulPerf_inverts_native31 :
    (perfectCone31 R).IsInvertedBy (qAc R ⋙ (nativeKoszulDerived31 s ⋙ qKoszulPerf31 s)) := by
  intro A B f hf
  exact (nativeKoszulPerfectConeFamily31 s).Q_inverts
    ((qAc R ⋙ nativeKoszulDerived31 s).map f)
    ((perfectCone31 R).map_mem_map (qAc R ⋙ nativeKoszulDerived31 s) f hf)

def nativeKoszulAfterPerf31 : SecondDerived31 R ⥤ nativeKoszulSecondDerived31 s :=
  qPerfLift31 (nativeKoszulDerived31 s ⋙ qKoszulPerf31 s) (qKoszulPerf_inverts_native31 s)

theorem nativeKoszulAfterPerf_map31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (nativeKoszulAfterPerf31 s).map ((qPerf31 R).map ((qAc R).map f)) =
      (qKoszulPerf31 s).map ((KoszulBounded31.q31 F).map (nativeKoszulHom31 s f)) := by
  calc
    _ = (qKoszulPerf31 s).map ((nativeKoszulDerived31 s).map ((qAc R).map f)) :=
      qPerf_lift_map31 (nativeKoszulDerived31 s ⋙ qKoszulPerf31 s)
        (qKoszulPerf_inverts_native31 s) ((qAc R).map f)
    _ = _ := congrArg (fun u => (qKoszulPerf31 s).map u) (nativeKoszulDerived_map31 s f)

#print axioms nativeKoszulPerfectConeFamily31
#print axioms qKoszulPerf_inverts_native31
#print axioms nativeKoszulAfterPerf31
#print axioms nativeKoszulAfterPerf_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
