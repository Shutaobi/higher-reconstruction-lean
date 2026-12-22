import HigherReconstruction.DiagonalBRTVNativeConePredecessorInputInv31
import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorNullFill31

/-! A genuine native nullhomotopy of g≫f yields the literal factor
(-H,g) through Cone(f)[-1]. The exact predecessor recovers the same g. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open NativeHomotopy (NativeHomotopic)
universe u
variable {R : Type u} [CommRing R]

private def actualNativeConePredFactorAtSucc31 {X A B : BoundedCoh R}
    (g : X ⟶ A) (f : A ⟶ B)
    (H : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] B.cochain.X j) (j : ℤ) :
    X.cochain.X (j+1) →ₗ[R] (nativeShift31 (chainCone31 f) (-1)).cochain.X (j+1) :=
  (actualNativeConePredShiftInput31 (chainCone31 f) j).comp
    ((-(H j)).prod ((show Chain X.cochain A.cochain from g).app (j+1)))

private def actualNativeConePredFactorComponent31 {X A B : BoundedCoh R}
    (g : X ⟶ A) (f : A ⟶ B)
    (H : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] B.cochain.X j) (i : ℤ) :
    X.cochain.X i →ₗ[R] (nativeShift31 (chainCone31 f) (-1)).cochain.X i :=
  let e : (i-1)+1 = i := by omega
  (castComponent (nativeShift31 (chainCone31 f) (-1)) e).comp
    ((actualNativeConePredFactorAtSucc31 g f H (i-1)).comp (castComponent X e.symm))

private theorem actualNativeConePredFactorAtSucc_cast31 {X A B : BoundedCoh R}
    (g : X ⟶ A) (f : A ⟶ B)
    (H : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] B.cochain.X j)
    {i j : ℤ} (e : i = j) (x : X.cochain.X (i+1)) :
    castComponent (nativeShift31 (chainCone31 f) (-1)) (congrArg (fun u : ℤ => u+1) e)
      (actualNativeConePredFactorAtSucc31 g f H i x) =
    actualNativeConePredFactorAtSucc31 g f H j
      (castComponent X (congrArg (fun u : ℤ => u+1) e) x) := by
  cases e
  rfl

private theorem actualNativeConePredFactorInput_loop31 (X : BoundedCoh R)
    {i j : ℤ} (e : i = j) (x : X.cochain.X i) :
    castComponent X e.symm (castComponent X e x) = x := by
  cases e
  rfl

private theorem actualNativeConePredFactorComponent_adjacent31 {X A B : BoundedCoh R}
    (g : X ⟶ A) (f : A ⟶ B)
    (H : ∀ j : ℤ, X.cochain.X (j+1) →ₗ[R] B.cochain.X j)
    (j : ℤ) (x : X.cochain.X (j+1)) :
    actualNativeConePredFactorComponent31 g f H (j+1) x =
      actualNativeConePredShiftInput31 (chainCone31 f) j
        (-(H j x), (show Chain X.cochain A.cochain from g).app (j+1) x) := by
  let e : (j+1)-1 = j := by omega
  let e' := congrArg (fun u : ℤ => u+1) e
  let V := nativeShift31 (chainCone31 f) (-1)
  change castComponent V e'
    (actualNativeConePredFactorAtSucc31 g f H ((j+1)-1) (castComponent X e'.symm x)) =
      actualNativeConePredFactorAtSucc31 g f H j x
  calc
    _ = actualNativeConePredFactorAtSucc31 g f H j
        (castComponent X e' (castComponent X e'.symm x)) :=
      actualNativeConePredFactorAtSucc_cast31 g f H e (castComponent X e'.symm x)
    _ = _ := congrArg (actualNativeConePredFactorAtSucc31 g f H j)
      (actualNativeConePredFactorInput_loop31 X e'.symm x)

private theorem actualNativeConePredFactor_chain_ext31 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

theorem actualNativeConePred_factorNativeNull31 {X A B : BoundedCoh R}
    (g : X ⟶ A) (f : A ⟶ B)
    (h : NativeHomotopic (A:=X) (B:=B) (g ≫ f) (actualNativeConePredZeroChain31 X B)) :
    ∃ l : X ⟶ nativeShift31 (chainCone31 f) (-1),
      l ≫ actualNativeChainConePredecessorProjection31 f = g := by
  obtain ⟨H,hH⟩ := h
  let D := chainCone31 f
  let F : Chain A.cochain B.cochain := f
  let G : Chain X.cochain A.cochain := g
  let l : Chain X.cochain (nativeShift31 D (-1)).cochain := {
    app := actualNativeConePredFactorComponent31 g f H
    comm i x := by
      obtain ⟨j,hj⟩ : ∃ j : ℤ, j+1 = i := ⟨i-1, by omega⟩
      subst i
      rw [actualNativeConePredFactorComponent_adjacent31 g f H j x,
        actualNativeConePredFactorComponent_adjacent31 g f H (j+1) (X.cochain.d (j+1) x),
        actualNativeConePredShiftInput_d31]
      have hd : D.cochain.d j (-(H j x),G.app (j+1) x) =
          (-( -(H (j+1) (X.cochain.d (j+1) x)), G.app (j+1+1) (X.cochain.d (j+1) x)) :
            D.cochain.X (j+1)) := by
        apply Prod.ext
        · change B.cochain.d j (-(H j x)) + F.app (j+1) (G.app (j+1) x) =
            -(-(H (j+1) (X.cochain.d (j+1) x)))
          have e := hH j x
          change F.app (j+1) (G.app (j+1) x) - 0 =
            B.cochain.d j (H j x) + H (j+1) (X.cochain.d (j+1) x) at e
          rw [sub_zero] at e
          rw [map_neg,neg_neg,e,← add_assoc,neg_add_cancel,zero_add]
        · change -A.cochain.d (j+1) (G.app (j+1) x) =
            -(G.app (j+1+1) (X.cochain.d (j+1) x))
          rw [G.comm]
      rw [hd,map_neg,neg_neg] }
  refine ⟨l,?_⟩
  apply actualNativeConePredFactor_chain_ext31
  intro i x
  obtain ⟨j,hj⟩ : ∃ j : ℤ, j+1 = i := ⟨i-1, by omega⟩
  subst i
  change (show Chain (nativeShift31 D (-1)).cochain A.cochain from
    actualNativeChainConePredecessorProjection31 f).app (j+1)
      (actualNativeConePredFactorComponent31 g f H (j+1) x) = G.app (j+1) x
  rw [actualNativeConePredFactorComponent_adjacent31 g f H j x,
    actualNativeConePredShiftInput_projection31]

#print axioms actualNativeConePred_factorNativeNull31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
