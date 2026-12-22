import HigherReconstruction.DiagonalBRTVNativeChainConeSourceFillRows31
import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorNullFill31

/-! Interpret the real native degree-minus-one homotopy of g≫f[1]
as the first row of a map into Cone(f). The coordinate proof keeps the
minus sign of the B[1] differential and the very same g in the second slot. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open NativeHomotopy (NativeHomotopic)
universe u
variable {R : Type u} [CommRing R]

def ActualNativeConeSourceObstructionNull31 {X A B : BoundedCoh R}
    (f : A ⟶ B) (g : X ⟶ nativeShift31 A 1) : Prop :=
  NativeHomotopic (A:=X) (B:=nativeShift31 B 1)
    (g ≫ actualNativeConeShiftMap31 f 1)
    (actualNativeConePredZeroChain31 X (nativeShift31 B 1))

private theorem actualNativeConeSourceNullIndex31 (i : ℤ) : i = (i-1)+1 := by omega

private def actualNativeConeSourceNullRow31 {X B : BoundedCoh R}
    (H : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] B.cochain.X (j+1)) (i : ℤ) :
    X.cochain.X i →ₗ[R] B.cochain.X i :=
  (castComponent B (actualNativeConeSourceNullIndex31 i).symm).comp
    ((H (i-1)).comp (castComponent X (actualNativeConeSourceNullIndex31 i)))

private theorem actualNativeConeSourceH_cast31 {X B : BoundedCoh R}
    (H : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] B.cochain.X (j+1))
    {i j : ℤ} (e : i = j) (x : X.cochain.X (i+1)) :
    castComponent B (congrArg (fun m : ℤ => m+1) e) (H i x) =
      H j (castComponent X (congrArg (fun m : ℤ => m+1) e) x) := by
  cases e
  rfl

private theorem actualNativeConeSourceH_cast_loop31 (X : BoundedCoh R)
    {i j : ℤ} (e : i = j) (x : X.cochain.X i) :
    castComponent X e.symm (castComponent X e x) = x := by
  cases e
  rfl

private theorem actualNativeConeSourceNullRow_adjacent31 {X B : BoundedCoh R}
    (H : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] B.cochain.X (j+1))
    (j : ℤ) (x : X.cochain.X (j+1)) :
    actualNativeConeSourceNullRow31 (X:=X) (B:=B) H (j+1) x = H j x := by
  let e : (j+1)-1 = j := by omega
  let e' := congrArg (fun m : ℤ => m+1) e
  change castComponent B e' (H ((j+1)-1) (castComponent X e'.symm x)) = H j x
  calc
    _ = H j (castComponent X e' (castComponent X e'.symm x)) :=
      actualNativeConeSourceH_cast31 (X:=X) (B:=B) H e (castComponent X e'.symm x)
    _ = H j x := congrArg (H j) (actualNativeConeSourceH_cast_loop31 X e'.symm x)

theorem actualNativeChainConeSource_nullFill31 {X A B : BoundedCoh R}
    (f : A ⟶ B) (g : X ⟶ nativeShift31 A 1) (h : ActualNativeConeSourceObstructionNull31 f g) :
    ∃ l : X ⟶ chainCone31 f, l ≫ actualNativeChainConeSourceProjection31 f = g := by
  obtain ⟨H,hH⟩ := h
  let J : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] B.cochain.X (j+1) := H
  let F : Chain A.cochain B.cochain := f
  let G : Chain X.cochain (nativeShift31 A 1).cochain := g
  let H₀ : ActualNativeConeSourceFillRows31 f g := by
    refine ⟨actualNativeConeSourceNullRow31 (X:=X) (B:=B) J,?_⟩
    intro i x
    obtain ⟨j,hj⟩ : ∃ j : ℤ, j+1 = i := ⟨i-1, by omega⟩
    subst i
    have e := hH j x
    change F.app (j+1+1) (G.app (j+1) x) - 0 =
      (show B.cochain.X (j+1+1) from (nativeShift31 B 1).cochain.d j (J j x)) +
        J (j+1) (X.cochain.d (j+1) x) at e
    rw [sub_zero, actualNativeShiftOneSigned_d31] at e
    rw [actualNativeConeSourceNullRow_adjacent31 (X:=X) (B:=B) J j x,
      actualNativeConeSourceNullRow_adjacent31 (X:=X) (B:=B) J (j+1) (X.cochain.d (j+1) x), e]
    change B.cochain.d (j+1) (J j x) +
      (-(B.cochain.d (j+1) (J j x)) + J (j+1) (X.cochain.d (j+1) x)) =
        J (j+1) (X.cochain.d (j+1) x)
    rw [← add_assoc, add_neg_cancel, zero_add]
  exact ⟨actualNativeChainConeSourceFillMap31 H₀, actualNativeChainConeSourceFillMap_project31 H₀⟩

#print axioms ActualNativeConeSourceObstructionNull31
#print axioms actualNativeChainConeSource_nullFill31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
