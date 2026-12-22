import HigherReconstruction.DiagonalBRTVNativeChainConeTargetInclusion31
import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorNullFill31

/-! If the actual target inclusion kills a raw arrow by a homotopy, the
second slot gives a chain map through f and the first slot gives a
homotopy to its composite. Both slots are read from that one homotopy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open NativeHomotopy (NativeHomotopic)
universe u
variable {R : Type u} [CommRing R]

private def actualNativeConeTargetHSecondAtSucc31 {X A B : BoundedCoh R}
    (f : A ⟶ B) (H : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] (chainCone31 f).cochain.X j)
    (j : ℤ) : X.cochain.X (j+1) →ₗ[R] A.cochain.X (j+1) :=
  (LinearMap.snd R (B.cochain.X j) (A.cochain.X (j+1))).comp (H j)

private def actualNativeConeTargetHSecond31 {X A B : BoundedCoh R}
    (f : A ⟶ B) (H : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] (chainCone31 f).cochain.X j)
    (i : ℤ) : X.cochain.X i →ₗ[R] A.cochain.X i :=
  let e : (i-1)+1 = i := by omega
  (castComponent A e).comp
    ((actualNativeConeTargetHSecondAtSucc31 (X:=X) f H (i-1)).comp (castComponent X e.symm))

private theorem actualNativeConeTargetHSecond_cast31 {X A B : BoundedCoh R}
    (f : A ⟶ B) (H : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] (chainCone31 f).cochain.X j)
    {i j : ℤ} (e : i = j) (x : X.cochain.X (i+1)) :
    castComponent A (congrArg (fun u : ℤ => u+1) e)
      (actualNativeConeTargetHSecondAtSucc31 (X:=X) f H i x) =
      actualNativeConeTargetHSecondAtSucc31 (X:=X) f H j
        (castComponent X (congrArg (fun u : ℤ => u+1) e) x) := by
  cases e
  rfl

private theorem actualNativeConeTargetHSecond_loop31 (X : BoundedCoh R)
    {i j : ℤ} (e : i = j) (x : X.cochain.X i) :
    castComponent X e.symm (castComponent X e x) = x := by
  cases e
  rfl

private theorem actualNativeConeTargetHSecond_adjacent31 {X A B : BoundedCoh R}
    (f : A ⟶ B) (H : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] (chainCone31 f).cochain.X j)
    (j : ℤ) (x : X.cochain.X (j+1)) :
    actualNativeConeTargetHSecond31 (X:=X) f H (j+1) x =
      (show B.cochain.X j × A.cochain.X (j+1) from H j x).2 := by
  let e : (j+1)-1 = j := by omega
  let e' := congrArg (fun u : ℤ => u+1) e
  change castComponent A e'
    (actualNativeConeTargetHSecondAtSucc31 (X:=X) f H ((j+1)-1) (castComponent X e'.symm x)) =
      actualNativeConeTargetHSecondAtSucc31 (X:=X) f H j x
  calc
    _ = actualNativeConeTargetHSecondAtSucc31 (X:=X) f H j
        (castComponent X e' (castComponent X e'.symm x)) :=
      actualNativeConeTargetHSecond_cast31 (X:=X) f H e (castComponent X e'.symm x)
    _ = _ := congrArg (actualNativeConeTargetHSecondAtSucc31 (X:=X) f H j)
      (actualNativeConeTargetHSecond_loop31 X e'.symm x)

theorem actualNativeConeTargetInclusion_factorNativeNull31 {X A B : BoundedCoh R}
    (a : X ⟶ B) (f : A ⟶ B)
    (h : NativeHomotopic (A:=X) (B:=chainCone31 f) (a ≫ actualNativeChainConeTargetInclusion31 f)
      (actualNativeConePredZeroChain31 X (chainCone31 f))) :
    ∃ g : X ⟶ A, NativeHomotopic (A:=X) (B:=B) a (g ≫ f) := by
  obtain ⟨H,hH⟩ := h
  let J (j : ℤ) (x : X.cochain.X (j+1)) : B.cochain.X j × A.cochain.X (j+1) := H j x
  let A' : Chain X.cochain B.cochain := a
  let F : Chain A.cochain B.cochain := f
  let G : Chain X.cochain A.cochain := {
    app := actualNativeConeTargetHSecond31 (X:=X) f H
    comm i x := by
      obtain ⟨j,hj⟩ : ∃ j : ℤ, j+1 = i := ⟨i-1, by omega⟩
      subst i
      rw [actualNativeConeTargetHSecond_adjacent31 (X:=X) f H j x,
        actualNativeConeTargetHSecond_adjacent31 (X:=X) f H (j+1) (X.cochain.d (j+1) x)]
      have e := congrArg
        (fun z : B.cochain.X (j+1) × A.cochain.X (j+1+1) => z.2) (hH j x)
      change (0 : A.cochain.X (j+1+1)) - 0 =
        -A.cochain.d (j+1) (J j x).2 + (J (j+1) (X.cochain.d (j+1) x)).2 at e
      rw [sub_zero] at e
      calc
        A.cochain.d (j+1) (J j x).2 = A.cochain.d (j+1) (J j x).2 + 0 := (add_zero _).symm
        _ = _ := by rw [e,← add_assoc,add_neg_cancel,zero_add] }
  refine ⟨G, ⟨fun j => (LinearMap.fst R (B.cochain.X j) (A.cochain.X (j+1))).comp (H j),?_⟩⟩
  intro j x
  change A'.app (j+1) x - F.app (j+1) (actualNativeConeTargetHSecond31 (X:=X) f H (j+1) x) =
    B.cochain.d j (J j x).1 + (J (j+1) (X.cochain.d (j+1) x)).1
  have e := congrArg
    (fun z : B.cochain.X (j+1) × A.cochain.X (j+1+1) => z.1) (hH j x)
  change A'.app (j+1) x - 0 = B.cochain.d j (J j x).1 +
    F.app (j+1) (J j x).2 + (J (j+1) (X.cochain.d (j+1) x)).1 at e
  rw [sub_zero] at e
  rw [actualNativeConeTargetHSecond_adjacent31 (X:=X) f H j x, e]
  abel

#print axioms actualNativeConeTargetInclusion_factorNativeNull31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
