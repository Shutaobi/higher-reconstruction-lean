import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorProjection31

/-! Read the actual predecessor projection and shifted differential
on the component transport of the very same native cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeConePredInputIndex31 (i : ℤ) : i = (i+1)+(-1) := by omega

def actualNativeConePredShiftInput31 (D : BoundedCoh R) (i : ℤ) :
    D.cochain.X i →ₗ[R] (nativeShift31 D (-1)).cochain.X (i+1) :=
  castComponent D (actualNativeConePredInputIndex31 i)

theorem actualNativeConePredShiftInput_d31 (D : BoundedCoh R) (i : ℤ) (w : D.cochain.X i) :
    (nativeShift31 D (-1)).cochain.d (i+1) (actualNativeConePredShiftInput31 D i w) =
      -(actualNativeConePredShiftInput31 D (i+1) (D.cochain.d i w)) := by
  change degreeSign R (-1) • castComponent D
      (show ((i+1)+(-1))+1 = ((i+1)+1)+(-1) by omega)
      (D.cochain.d ((i+1)+(-1)) (castComponent D (actualNativeConePredInputIndex31 i) w)) =
    -(castComponent D (actualNativeConePredInputIndex31 (i+1)) (D.cochain.d i w))
  have hs : degreeSign R (-1 : ℤ) = -1 := by simp [degreeSign]
  rw [hs, neg_smul, one_smul, castComponent_d, castComponent_trans]

private theorem actualNativeConePredCastSnd31 {A B : BoundedCoh R} (f : A ⟶ B)
    {i j : ℤ} (e : i=j) (b : B.cochain.X i) (a : A.cochain.X (i+1)) :
    (show B.cochain.X j × A.cochain.X (j+1) from castComponent (chainCone31 f) e (b,a)).2 =
      castComponent A (congrArg (fun k : ℤ => k+1) e) a := by
  cases e
  rfl

private theorem actualNativeConePredCastTripleLoop31 (A : BoundedCoh R)
    {i j k : ℤ} (e : i = j) (e' : j = k) (e'' : k = i)
    (a : A.cochain.X i) :
    castComponent A e'' (castComponent A e' (castComponent A e a)) = a := by
  cases e
  cases e'
  change castComponent A rfl (castComponent A rfl (castComponent A rfl a)) = a
  rfl

theorem actualNativeConePredShiftInput_projection31 {A B : BoundedCoh R} (f : A ⟶ B)
    (i : ℤ) (b : B.cochain.X i) (a : A.cochain.X (i+1)) :
    (show Chain (nativeShift31 (chainCone31 f) (-1)).cochain A.cochain from
        actualNativeChainConePredecessorProjection31 f).app (i+1)
      (actualNativeConePredShiftInput31 (chainCone31 f) i (b,a)) = a := by
  let e₁ := actualNativeConePredInputIndex31 i
  let e₂ := (target_eq (i+1) (-1)).symm
  let e₃ := compDegree (i+1) (-1) 1
  let e₄ := congrArg (target (i+1)) (show (-1 : ℤ)+1=0 by decide)
  change actualNativeChainConePredecessorRep31 f (i+1)
    (castComponent (chainCone31 f) e₁ (b,a)) = a
  rw [actualNativeChainConePredecessorRep31, regrade_eval, compose_eval]
  change castComponent A e₄ (castComponent A e₃
    (show B.cochain.X (target (i+1) (-1)) × A.cochain.X (target (i+1) (-1)+1) from
      castComponent (chainCone31 f) e₂ (castComponent (chainCone31 f) e₁ (b,a))).2) = a
  have hc : castComponent (chainCone31 f) e₂ (castComponent (chainCone31 f) e₁ (b,a)) =
      castComponent (chainCone31 f) (e₁.trans e₂) (b,a) :=
    castComponent_trans (chainCone31 f) e₁ e₂ (b,a)
  rw [hc, actualNativeConePredCastSnd31 f (e₁.trans e₂) b a]
  let eA : (i+1) = target (target (i+1) (-1)) 1 :=
    congrArg (fun k : ℤ => k+1) (e₁.trans e₂)
  exact actualNativeConePredCastTripleLoop31 A eA e₃ e₄ a

#print axioms actualNativeConePredShiftInput_d31
#print axioms actualNativeConePredShiftInput_projection31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
