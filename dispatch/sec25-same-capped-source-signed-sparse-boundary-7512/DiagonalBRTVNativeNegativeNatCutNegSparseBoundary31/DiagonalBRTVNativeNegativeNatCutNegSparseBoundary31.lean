import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutNegClosed31

/-! On the same original capped source, a dual factorization on
the exact adjacent Nat rows supplies the genuine active-row
boundary of the actual strict chain. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
universe u
variable {R : Type u} [CommRing R]
variable (T : ActualNativeNegativeNatRows31 R) (n : ℕ) (C : ActualNativeNegativeNatCap31 T n)
variable (Y : BoundedCoh R) (g : actualNativeNegativeNatCutBounded31 T n C ⟶ Y)

theorem actualNativeNegativeNatCutNegSparseBoundary31 (j : ℕ) (h : j+1 < n)
    (hY : Subsingleton (Y.cochain.X (Int.negSucc (j+1))))
    (hDual : ∀ (φ : (T.term (j+1)).M →ₗ[R] Y.cochain.X (Int.negSucc j)),
      (∀ x : (T.term (j+1+1)).M, φ (T.d (j+1) x) = 0) →
      ∃ ψ : (T.term j).M →ₗ[R] Y.cochain.X (Int.negSucc j),
        ∀ y : (T.term (j+1)).M, ψ (T.d j y) = φ y) :
    ActualNativeSparseChainRowBoundary31 g (Int.negSucc j) := by
  let A := actualNativeNegativeNatCutBounded31 T n C
  let f : Chain A.cochain Y.cochain := g
  let e := actualNativeNegativeNatCutNegIn31 T n C j (by omega)
  let e' := actualNativeNegativeNatCutNegOut31 T n C j (by omega)
  let φ := (f.app (Int.negSucc j)).comp (actualNativeNegativeCohCast31 e.symm)
  obtain ⟨ψ,hψ⟩ := hDual φ (actualNativeNegativeNatCutNegClosed31 T n C Y f j h hY)
  refine ⟨ψ.comp (actualNativeNegativeCohCast31 e'),?_⟩
  intro x
  change f.app (Int.negSucc j) x =
    ψ (actualNativeNegativeCohCast31 e'
      (actualNativeNegativeNatD31 (actualNativeNegativeNatCutRows31 T n C) (Int.negSucc j) x))
  rw [actualNativeNegativeNatCutNegD_read31 T n C j (by omega : j < n) x, hψ]
  change f.app (Int.negSucc j) x =
    f.app (Int.negSucc j) (actualNativeNegativeCohCast31 e.symm (actualNativeNegativeCohCast31 e x))
  exact (congrArg (f.app (Int.negSucc j)) (actualNativeNegativeCohCast_loop31 e x)).symm

#print axioms actualNativeNegativeNatCutNegSparseBoundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
