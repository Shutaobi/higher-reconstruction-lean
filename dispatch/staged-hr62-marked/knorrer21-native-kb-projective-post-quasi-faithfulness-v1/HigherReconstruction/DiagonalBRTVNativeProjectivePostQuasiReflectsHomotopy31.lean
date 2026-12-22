import HigherReconstruction.DiagonalBRTVNativeProjectiveAcyclicDescentGlobal31
import HigherReconstruction.DiagonalBRTVNativeConePredecessorFactorNativeNull31

/-! Postcomposition by a native quasi-isomorphism detects homotopy
from the same bounded termwise-projective source. Factor the actual
difference through the original acyclic predecessor and contract it
by the already computed global homotopy row. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
open DiagonalTower (Chain)
open DiagonalEnriched (Acyclic)
open NativeHomotopy (NativeHomotopic)
open NativeProjectiveAcyclicDescent31 (globalHomRow31 globalHomRow_identity31)
universe u
variable {R : Type u} [CommRing R]

private def actualNativeProjectiveChainSub31 {P A : BoundedCoh R}
    (f g : P ⟶ A) : P ⟶ A := by
  let F : Chain P.cochain A.cochain := f
  let G : Chain P.cochain A.cochain := g
  exact (show Chain P.cochain A.cochain from {
    app i := F.app i - G.app i
    comm i x := by
      change A.cochain.d i (F.app i x - G.app i x) =
        F.app (i+1) (P.cochain.d i x) - G.app (i+1) (P.cochain.d i x)
      rw [map_sub, F.comm, G.comm] })

theorem actualNativeProjectivePostQuasiReflectsHomotopy31 {P A B : BoundedCoh R}
    (hP : NativeBoundedProjective31 P) (s : A ⟶ B) (hs : (quasiIso R) s)
    (f g : P ⟶ A) (h : NativeHomotopic (A:=P) (B:=B) (f ≫ s) (g ≫ s)) :
    NativeHomotopic (A:=P) (B:=A) f g := by
  let F : Chain P.cochain A.cochain := f
  let G : Chain P.cochain A.cochain := g
  let S : Chain A.cochain B.cochain := s
  let d : P ⟶ A := actualNativeProjectiveChainSub31 f g
  have hNull : NativeHomotopic (A:=P) (B:=B) (d ≫ s) (actualNativeConePredZeroChain31 P B) := by
    obtain ⟨H,hH⟩ := h
    refine ⟨H,?_⟩
    intro i x
    change S.app (i+1) (F.app (i+1) x - G.app (i+1) x) - 0 =
      B.cochain.d i (H i x) + H (i+1) (P.cochain.d (i+1) x)
    rw [map_sub, sub_zero]
    exact hH i x
  let V := nativeShift31 (chainCone31 s) (-1)
  have hV : Acyclic V.cochain :=
    actualNativeConePredShiftMinusOne_acyclic31 (chainCone31 s) ((chainCone31_acyclic_iff s).mpr hs)
  let p : V ⟶ A := actualNativeChainConePredecessorProjection31 s
  obtain ⟨l,hl⟩ := actualNativeConePred_factorNativeNull31 d s hNull
  let L : Chain P.cochain V.cochain := l
  let Q : Chain V.cochain A.cochain := p
  let H : ∀ i : ℤ, P.cochain.X (i+1) →ₗ[R] V.cochain.X i :=
    globalHomRow31 (P:=P) (C:=V.cochain) L hV hP
  refine ⟨fun i => (Q.app i).comp (H i),?_⟩
  intro i x
  have hRow : L.app (i+1) x =
      V.cochain.d i (H i x) + H (i+1) (P.cochain.d (i+1) x) :=
    globalHomRow_identity31 (P:=P) (C:=V.cochain) L hV hP i x
  have hRead : Q.app (i+1) (L.app (i+1) x) =
      F.app (i+1) x - G.app (i+1) x :=
    congrArg (fun a : P ⟶ A => (show Chain P.cochain A.cochain from a).app (i+1) x) hl
  change F.app (i+1) x - G.app (i+1) x =
    A.cochain.d i (Q.app i (H i x)) + Q.app (i+1) (H (i+1) (P.cochain.d (i+1) x))
  rw [Q.comm i (H i x), ← map_add, ← hRow]
  exact hRead.symm

#print axioms actualNativeProjectivePostQuasiReflectsHomotopy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
