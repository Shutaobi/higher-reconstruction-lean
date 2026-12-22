import HigherReconstruction.DiagonalBRTVNativeChainConeUnshiftedBoundaryFill31
import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorRows31

/-! A nullhomotopy of c after the same strict predecessor projection
really fills along the original denominator f, with the same target T. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

open NativeHomotopy (NativeHomotopic)

def actualNativeConePredZeroChain31 (A B : BoundedCoh R) : A ⟶ B :=
  (show Chain A.cochain B.cochain from {
    app _ := 0
    comm _ _ := by simp only [LinearMap.zero_apply, map_zero] })

def actualNativeConeUnshiftedBoundaryOfPredNull31 {A B T : BoundedCoh R}
    (f : A ⟶ B) (c : A ⟶ T)
    (h : NativeHomotopic (A:=nativeShift31 (chainCone31 f) (-1)) (B:=T)
      (actualNativeChainConePredecessorProjection31 f ≫ c) (actualNativeConePredZeroChain31 _ _)) :
    ActualNativeConeUnshiftedBoundaryRows31 f c := by
  classical
  let D := chainCone31 f
  let V := nativeShift31 D (-1)
  let p : Chain V.cochain A.cochain := actualNativeChainConePredecessorProjection31 f
  let C : Chain A.cochain T.cochain := c
  let H := Classical.choose h
  have hH := Classical.choose_spec h
  refine ⟨fun i => (H i).comp (actualNativeConePredShiftInput31 D i), ?_⟩
  intro i b a
  let w : D.cochain.X i := (b,a)
  let x := actualNativeConePredShiftInput31 D i w
  have he := hH i x
  change C.app (i+1) (p.app (i+1) x) - 0 =
    T.cochain.d i (H i x) + H (i+1) (V.cochain.d (i+1) x) at he
  have hp : p.app (i+1) x = a := actualNativeConePredShiftInput_projection31 f i b a
  have hd : V.cochain.d (i+1) x =
      -(actualNativeConePredShiftInput31 D (i+1) (D.cochain.d i w)) :=
    actualNativeConePredShiftInput_d31 D i w
  rw [hp, sub_zero, hd, map_neg] at he
  simpa only [sub_eq_add_neg] using he

theorem actualNativeConePred_nullFill31 {A B T : BoundedCoh R}
    (f : A ⟶ B) (c : A ⟶ T)
    (h : NativeHomotopic (A:=nativeShift31 (chainCone31 f) (-1)) (B:=T)
      (actualNativeChainConePredecessorProjection31 f ≫ c) (actualNativeConePredZeroChain31 _ _)) :
    ∃ t : B ⟶ T, NativeHomotopic (A:=A) (B:=T) c (f ≫ t) := by
  let H := actualNativeConeUnshiftedBoundaryOfPredNull31 f c h
  exact ⟨actualNativeConeUnshiftedFillMap31 H, actualNativeConeUnshiftedFill_homotopy31 H⟩

#print axioms actualNativeConeUnshiftedBoundaryOfPredNull31
#print axioms actualNativeConePred_nullFill31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
