import HigherReconstruction.DiagonalBRTVNativeBoundedShiftOne31

/-! The native signed shift by one really sends the exact perfect
pullback predicate to itself, through the same first localization. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable (R : Type u) [CommRing R]

def shiftOneBoundedFunctor31 : BoundedCoh R ⥤ BoundedCoh R where
  obj X := shiftOne31 X
  map f := shiftOneMap31 f
  map_id _ := rfl
  map_comp _ _ := rfl

theorem shiftOne_toDerived_inverts31 :
    (quasiIso R).IsInvertedBy (shiftOneBoundedFunctor31 R ⋙ qAc R) := by
  intro A B f hf
  change IsIso ((qAc R).map (shiftOneMap31 f))
  exact qAc_inverts (shiftOneMap31 f) (shiftOneMap31_quasi f hf)

def shiftOneDerived31 : FirstDerived R ⥤ FirstDerived R :=
  qAcLift (shiftOneBoundedFunctor31 R ⋙ qAc R) (shiftOne_toDerived_inverts31 R)

def shiftOneDerivedObjIso31 (A : BoundedCoh R) :
    (shiftOneDerived31 R).obj ((qAc R).obj A) ≅ (qAc R).obj (shiftOne31 A) :=
  eqToIso (congrArg (fun F : BoundedCoh R ⥤ FirstDerived R => F.obj A)
    (qAc_lift_fac (shiftOneBoundedFunctor31 R ⋙ qAc R) (shiftOne_toDerived_inverts31 R)))

theorem nativePerfectK_shiftOne31 {A : BoundedCoh R} (h : nativePerfectK31 R A) :
    nativePerfectK31 R (shiftOne31 A) := by
  obtain ⟨P,hP,⟨i⟩⟩ := h
  exact ⟨shiftOne31 P,shiftOne31_projective hP,⟨
    (shiftOneDerivedObjIso31 R P).symm.trans
      (((shiftOneDerived31 R).mapIso i).trans (shiftOneDerivedObjIso31 R A))⟩⟩

#print axioms shiftOne_toDerived_inverts31
#print axioms nativePerfectK_shiftOne31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
