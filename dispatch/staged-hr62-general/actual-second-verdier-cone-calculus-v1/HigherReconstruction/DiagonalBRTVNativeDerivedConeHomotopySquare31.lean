import HigherReconstruction.DiagonalBRTVNativePerfectConeLocalization31
import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy
import HigherReconstruction.DiagonalConeMatrix

/-! The actual standard mapping cone respects a native homotopy
commutative square with quasi-isomorphisms in both vertical columns.
The comparison map uses the literal two diagonal blocks and literal
degree-minus-one homotopy; no abstract cone functor is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

open CategoryTheory
open NativeHomotopy (NativeHomotopic)
open DiagonalTower (Chain Quasi)
open DiagonalEnriched (matrix_quasi)
universe u
variable {R : Type u} [CommRing R]
variable {A B C D : BoundedCoh R}
variable (f : A ⟶ B) (g : C ⟶ D) (p : A ⟶ C) (q : B ⟶ D)

def nativeChainConeSquare31 (H : ∀ i, A.cochain.X (i+1) →ₗ[R] D.cochain.X i)
    (hH : ∀ i x, q.app (i+1) (f.app (i+1) x) - g.app (i+1) (p.app (i+1) x) =
      D.cochain.d i (H i x) + H (i+1) (A.cochain.d (i+1) x)) :
    chainCone31 f ⟶ chainCone31 g :=
  (show Chain (chainCone31 f).cochain (chainCone31 g).cochain from {
    app i := (((q.app i).comp (LinearMap.fst R _ _)) +
      (H i).comp (LinearMap.snd R _ _)).prod ((p.app (i+1)).comp (LinearMap.snd R _ _))
    comm i := by
      rintro ⟨b,a⟩
      apply Prod.ext
      · change D.cochain.d i (q.app i b + H i a) + g.app (i+1) (p.app (i+1) a) =
          q.app (i+1) (B.cochain.d i b + f.app (i+1) a) + H (i+1) (-A.cochain.d (i+1) a)
        rw [map_add,q.comm,map_add,map_neg,sub_eq_iff_eq_add.mp (hH i a)]
        abel
      · change -C.cochain.d (i+1) (p.app (i+1) a) =
          p.app (i+1+1) (-A.cochain.d (i+1) a)
        rw [map_neg,p.comm] })

theorem nativeChainConeSquare_quasi31 (H : ∀ i, A.cochain.X (i+1) →ₗ[R] D.cochain.X i)
    (hH : ∀ i x, q.app (i+1) (f.app (i+1) x) - g.app (i+1) (p.app (i+1) x) =
      D.cochain.d i (H i x) + H (i+1) (A.cochain.d (i+1) x))
    (hp : (quasiIso R) p) (hq : (quasiIso R) q) :
    (quasiIso R) (nativeChainConeSquare31 f g p q H hH) := by
  let F := (show Chain A.cochain B.cochain from f)
  let G := (show Chain C.cochain D.cochain from g)
  let c : Chain (DiagonalTriangle.mappingCone F) (DiagonalTriangle.mappingCone G) :=
    nativeChainConeSquare31 f g p q H hH
  have hl (i : ℤ) (x : B.cochain.X i) : c.app i (x,0) = (q.app i x,0) := by
    change (q.app i x + H i 0, p.app (i+1) 0) = (q.app i x,0)
    rw [map_zero,map_zero,add_zero]
  have hr (i : ℤ) (x : (DiagonalTriangle.mappingCone F).X i) :
      (c.app i x).2 = p.app (i+1) x.2 := rfl
  exact matrix_quasi p q c hl hr hp hq

theorem nativeChainCone_iso_of_homotopySquare31
    (h : NativeHomotopic (A:=A) (B:=D) (f ≫ q) (p ≫ g))
    (hp : (quasiIso R) p) (hq : (quasiIso R) q) :
    Nonempty ((qAc R).obj (chainCone31 f) ≅ (qAc R).obj (chainCone31 g)) := by
  obtain ⟨H,hH⟩ := h
  let c := nativeChainConeSquare31 f g p q H hH
  letI : IsIso ((qAc R).map c) := qAc_inverts c (nativeChainConeSquare_quasi31 f g p q H hH hp hq)
  exact ⟨asIso ((qAc R).map c)⟩

theorem nativePerfectCone_iff_of_homotopySquare31
    (h : NativeHomotopic (A:=A) (B:=D) (f ≫ q) (p ≫ g))
    (hp : (quasiIso R) p) (hq : (quasiIso R) q) :
    (perfectCone31 R) f ↔ (perfectCone31 R) g := by
  obtain ⟨e⟩ := nativeChainCone_iso_of_homotopySquare31 f g p q h hp hq
  exact nativePerfectK31_iff_of_derivedIso e

#print axioms nativeChainConeSquare_quasi31
#print axioms nativeChainCone_iso_of_homotopySquare31
#print axioms nativePerfectCone_iff_of_homotopySquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
