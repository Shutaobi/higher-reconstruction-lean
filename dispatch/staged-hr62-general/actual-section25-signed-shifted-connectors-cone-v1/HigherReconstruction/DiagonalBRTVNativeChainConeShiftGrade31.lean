import HigherReconstruction.DiagonalBRTVNativeIntegralShiftChain31
import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31

/-! The same signed integral shift and literal cone, in the two actual
orders. The comparison on a grade fixes the target slot and acts on the
source slot by the exact index cast and the degree sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

abbrev actualNativeConeShiftMap31 {A B : BoundedCoh R} (f : A ⟶ B) (r : ℤ) :
    nativeShift31 A r ⟶ nativeShift31 B r :=
  nativeShiftChain31 (A:=A) (B:=B) (show Chain A.cochain B.cochain from f) r

theorem actualNativeConeShiftIndex31 (i r : ℤ) : (i+r)+1 = (i+1)+r := by omega

theorem actualNativeConeShift_sign_sq31 (r : ℤ) :
    degreeSign R r * degreeSign R r = 1 := by
  by_cases h : r % 2 = 0 <;> simp [degreeSign,h]

theorem actualNativeConeShift_cast_loop31 (A : BoundedCoh R) {i : ℤ} (e : i = i)
    (x : A.cochain.X i) : castComponent A e x = x := rfl

theorem actualNativeConeShift_chain_cast31 {A B : BoundedCoh R}
    (g : Chain A.cochain B.cochain) {i j : ℤ} (e : i = j) (x : A.cochain.X i) :
    g.app j (castComponent A e x) = castComponent B e (g.app i x) := by
  cases e
  rfl

theorem actualNativeConeShift_shift_d31 (A : BoundedCoh R) (r i : ℤ)
    (x : A.cochain.X (i+r)) :
    (nativeShift31 A r).cochain.d i x =
      degreeSign R r • castComponent A (actualNativeConeShiftIndex31 i r)
        (A.cochain.d (i+r) x) := rfl

theorem actualNativeConeShift_cone_d31 {A B : BoundedCoh R}
    (f : A ⟶ B) (i : ℤ) (b : B.cochain.X i) (a : A.cochain.X (i+1)) :
    (chainCone31 f).cochain.d i (b,a) =
      (B.cochain.d i b + (show Chain A.cochain B.cochain from f).app (i+1) a,
        -A.cochain.d (i+1) a) := rfl

theorem actualNativeConeShift_cone_cast31 {A B : BoundedCoh R} (f : A ⟶ B)
    {i j : ℤ} (e : i = j) (b : B.cochain.X i) (a : A.cochain.X (i+1)) :
    castComponent (chainCone31 f) e (b,a) =
      (castComponent B e b, castComponent A (congrArg (fun t : ℤ => t+1) e) a) := by
  cases e
  rfl

def actualNativeConeShiftSignedCast31 (A : BoundedCoh R) (r : ℤ)
    {i j : ℤ} (e : i = j) : A.cochain.X i ≃ₗ[R] A.cochain.X j where
  toFun x := degreeSign R r • castComponent A e x
  invFun x := degreeSign R r • castComponent A e.symm x
  left_inv x := by
    cases e
    change degreeSign R r • (degreeSign R r • x) = x
    rw [smul_smul, actualNativeConeShift_sign_sq31, one_smul]
  right_inv x := by
    cases e
    change degreeSign R r • (degreeSign R r • x) = x
    rw [smul_smul, actualNativeConeShift_sign_sq31, one_smul]
  map_add' x y := by simp only [map_add, smul_add]
  map_smul' c x := by
    change degreeSign R r • castComponent A e (c • x) =
      c • (degreeSign R r • castComponent A e x)
    simp only [map_smul, smul_smul, mul_comm (degreeSign R r) c]

def actualNativeChainConeShiftGradeIso31 {A B : BoundedCoh R}
    (f : A ⟶ B) (r i : ℤ) :
    (chainCone31 (actualNativeConeShiftMap31 f r)).cochain.X i ≃ₗ[R]
      (nativeShift31 (chainCone31 f) r).cochain.X i := by
  change (B.cochain.X (i+r) × A.cochain.X ((i+1)+r)) ≃ₗ[R]
    (B.cochain.X (i+r) × A.cochain.X ((i+r)+1))
  exact LinearEquiv.prodCongr (LinearEquiv.refl R (B.cochain.X (i+r)))
    (actualNativeConeShiftSignedCast31 A r (actualNativeConeShiftIndex31 i r).symm)

theorem actualNativeChainConeShiftGradeIso_apply31 {A B : BoundedCoh R}
    (f : A ⟶ B) (r i : ℤ) (b : B.cochain.X (i+r)) (a : A.cochain.X ((i+1)+r)) :
    actualNativeChainConeShiftGradeIso31 f r i (b,a) =
      (b, degreeSign R r • castComponent A (actualNativeConeShiftIndex31 i r).symm a) := rfl

theorem actualNativeChainConeShiftGradeIso_symm_apply31 {A B : BoundedCoh R}
    (f : A ⟶ B) (r i : ℤ) (b : B.cochain.X (i+r)) (a : A.cochain.X ((i+r)+1)) :
    (actualNativeChainConeShiftGradeIso31 f r i).symm (b,a) =
      (b, degreeSign R r • castComponent A (actualNativeConeShiftIndex31 i r) a) := rfl

#print axioms actualNativeConeShiftMap31
#print axioms actualNativeConeShift_cone_cast31
#print axioms actualNativeChainConeShiftGradeIso31
#print axioms actualNativeChainConeShiftGradeIso_apply31
#print axioms actualNativeChainConeShiftGradeIso_symm_apply31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
