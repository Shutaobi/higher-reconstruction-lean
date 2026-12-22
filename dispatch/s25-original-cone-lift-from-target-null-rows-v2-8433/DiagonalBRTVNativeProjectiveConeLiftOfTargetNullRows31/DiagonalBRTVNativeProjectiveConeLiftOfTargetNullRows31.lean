import HigherReconstruction.DiagonalBRTVNativeChainConeTargetInclusion31
import HigherReconstruction.DiagonalBRTVNativeMappingConeTargetNullRow31
import HigherReconstruction.DiagonalBRTVNativeHomotopyMinus

/-! A nullhomotopy into the actual target inclusion of a bounded native
cone gives a chain lift through the very same original arrow. -/

noncomputable section

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

open CategoryTheory
open DiagonalTower (Chain)
open DiagonalTriangle (mappingCone_targetNullRow_readsLift31)
open NativeHomotopy (NativeHomotopic)

universe u

private def atNativeDegree31 {V : ℤ → Type u}
    (v : (n : ℤ) → V (n + 1)) (i : ℤ) : V i := by
  have h : i - 1 + 1 = i := by omega
  exact h ▸ v (i - 1)

private theorem nativeDegree_transport31 {V : ℤ → Type u}
    (v : (n : ℤ) → V (n + 1)) {i j : ℤ} (e : i = j) (h : i + 1 = j + 1) :
    (h ▸ v i : V (j + 1)) = v j := by
  cases e
  rfl

private theorem atNativeDegree_succ31 {V : ℤ → Type u}
    (v : (n : ℤ) → V (n + 1)) (n : ℤ) : atNativeDegree31 v (n + 1) = v n := by
  unfold atNativeDegree31
  exact nativeDegree_transport31 v (show (n + 1) - 1 = n by omega)
    (show (n + 1) - 1 + 1 = n + 1 by omega)

variable {R : Type u} [CommRing R]

theorem actualNativeProjectiveConeLiftOfTargetNullRows31 {P A B : BoundedCoh R}
    (s : A ⟶ B) (g : P ⟶ B)
    (H : ∀ n : ℤ, P.cochain.X (n + 1) →ₗ[R] (chainCone31 s).cochain.X n)
    (hH : ∀ (n : ℤ) (x : P.cochain.X (n + 1)),
      (show Chain P.cochain (chainCone31 s).cochain from
        g ≫ actualNativeChainConeTargetInclusion31 s).app (n + 1) x =
      (chainCone31 s).cochain.d n (H n x) + H (n + 1) (P.cochain.d (n + 1) x)) :
    ∃ f : P ⟶ A, NativeHomotopic (A := P) (B := B)
      (show Chain P.cochain B.cochain from f ≫ s) (show Chain P.cochain B.cochain from g) := by
  let F : Chain A.cochain B.cochain := s
  let G : Chain P.cochain B.cochain := g
  let u : ∀ n : ℤ, P.cochain.X (n + 1) →ₗ[R] A.cochain.X (n + 1) :=
    fun n => (LinearMap.snd R (B.cochain.X n) (A.cochain.X (n + 1))).comp (H n)
  let v : ∀ n : ℤ, P.cochain.X (n + 1) →ₗ[R] B.cochain.X n :=
    fun n => -((LinearMap.fst R (B.cochain.X n) (A.cochain.X (n + 1))).comp (H n))
  have read (n : ℤ) (x : P.cochain.X (n + 1)) :
      (A.cochain.d (n + 1) (u n x) = u (n + 1) (P.cochain.d (n + 1) x)) ∧
        (F.app (n + 1) (u n x) - G.app (n + 1) x =
          B.cochain.d n (v n x) + v (n + 1) (P.cochain.d (n + 1) x)) := by
    have hApp :
        (show Chain P.cochain (chainCone31 s).cochain from
          g ≫ actualNativeChainConeTargetInclusion31 s).app (n + 1) x =
        (show (chainCone31 s).cochain.X (n + 1) from (G.app (n + 1) x, 0)) :=
      actualNativeChainConeTargetInclusion_app31 s (n + 1) (G.app (n + 1) x)
    exact mappingCone_targetNullRow_readsLift31 F G n (H n) (H (n + 1)) x
      (hApp.symm.trans (hH n x))
  let f : Chain P.cochain A.cochain := {
    app := atNativeDegree31 u
    comm i x := by
      obtain ⟨n, hn⟩ : ∃ n : ℤ, n + 1 = i := ⟨i - 1, by omega⟩
      subst i
      simpa only [atNativeDegree_succ31] using (read n x).1 }
  refine ⟨(show P ⟶ A from f), ⟨v, ?_⟩⟩
  intro n x
  change F.app (n + 1) (atNativeDegree31
    (V := fun i => P.cochain.X i →ₗ[R] A.cochain.X i) u (n + 1) x) - G.app (n + 1) x =
    B.cochain.d n (v n x) + v (n + 1) (P.cochain.d (n + 1) x)
  simpa only [atNativeDegree_succ31] using (read n x).2

#print axioms actualNativeProjectiveConeLiftOfTargetNullRows31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
