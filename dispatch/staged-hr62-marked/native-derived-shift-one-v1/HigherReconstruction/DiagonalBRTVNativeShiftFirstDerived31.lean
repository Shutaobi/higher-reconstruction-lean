import HigherReconstruction.DiagonalBRTVNativeBoundedShiftOne31

/-! The same literal positive cohomological shift descends through the
actual first localization. Its action on a first-derived native arrow is
therefore the image of the original shifted chain map. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

def shiftBoundedFunctor31 (R : Type u) [CommRing R] : BoundedCoh R ⥤ BoundedCoh R where
  obj := shiftOne31
  map f := shiftOneMap31 f
  map_id _ := rfl
  map_comp _ _ := rfl

theorem shiftBounded_qAc_inverts31 :
    (quasiIso R).IsInvertedBy (shiftBoundedFunctor31 R ⋙ qAc R) := by
  intro A B f hf
  exact qAc_inverts ((shiftBoundedFunctor31 R).map f) (shiftOneMap31_quasi f hf)

def shiftFirstDerived31 (R : Type u) [CommRing R] : FirstDerived R ⥤ FirstDerived R :=
  qAcLift (shiftBoundedFunctor31 R ⋙ qAc R) shiftBounded_qAc_inverts31

theorem shiftFirstDerived_fac31 :
    qAc R ⋙ shiftFirstDerived31 R = shiftBoundedFunctor31 R ⋙ qAc R :=
  qAc_lift_fac (shiftBoundedFunctor31 R ⋙ qAc R) shiftBounded_qAc_inverts31

theorem shiftFirstDerived_map31 {A B : BoundedCoh R} (f : A ⟶ B) :
    (shiftFirstDerived31 R).map ((qAc R).map f) =
      (qAc R).map ((shiftBoundedFunctor31 R).map f) :=
  qAc_lift_map (shiftBoundedFunctor31 R ⋙ qAc R) shiftBounded_qAc_inverts31 f

#print axioms shiftBoundedFunctor31
#print axioms shiftFirstDerived_fac31
#print axioms shiftFirstDerived_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
