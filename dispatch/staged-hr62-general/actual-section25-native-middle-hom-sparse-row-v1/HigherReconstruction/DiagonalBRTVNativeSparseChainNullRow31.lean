import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorNullFill31

/-! Native chain maps into a complex supported at one degree. A genuine
nullhomotopy is equivalent to a factorization of the one active row
through the next source differential. No faithfulness of qAc is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open NativeHomotopy (NativeHomotopic)
universe u
variable {R : Type u} [CommRing R]

def ActualNativeSparseChainRowBoundary31 {X Y : BoundedCoh R}
    (g : X ⟶ Y) (q : ℤ) : Prop :=
  ∃ b : X.cochain.X (q+1) →ₗ[R] Y.cochain.X q, ∀ x : X.cochain.X q,
    (show Chain X.cochain Y.cochain from g).app q x = b (X.cochain.d q x)

private theorem actualNativeSparseChainDiff_zero31 (Y : BoundedCoh R) (q : ℤ)
    (hY : ∀ i : ℤ, i ≠ q → Subsingleton (Y.cochain.X i))
    (i : ℤ) (x : Y.cochain.X i) :
    Y.cochain.d i x = 0 := by
  by_cases h : i+1 = q
  · letI := hY i (by omega)
    rw [show x = 0 from Subsingleton.elim _ _, map_zero]
  · letI := hY (i+1) h
    exact Subsingleton.elim _ _

theorem actualNativeSparseChain_nativeNull_iff_rowBoundary31 {X Y : BoundedCoh R}
    (g : X ⟶ Y) (q : ℤ)
    (hY : ∀ i : ℤ, i ≠ q → Subsingleton (Y.cochain.X i)) :
    NativeHomotopic (A:=X) (B:=Y) g (actualNativeConePredZeroChain31 X Y) ↔
      ActualNativeSparseChainRowBoundary31 g q := by
  let G : Chain X.cochain Y.cochain := g
  constructor
  · rintro ⟨H,hH⟩
    refine ⟨H q,?_⟩
    intro x
    obtain ⟨i,hi⟩ : ∃ i : ℤ, i+1 = q := ⟨q-1, by omega⟩
    subst q
    have e := hH i x
    change G.app (i+1) x - 0 =
      Y.cochain.d i (H i x) + H (i+1) (X.cochain.d (i+1) x) at e
    rw [sub_zero,actualNativeSparseChainDiff_zero31 Y (i+1) hY,zero_add] at e
    exact e
  · rintro ⟨b,hb⟩
    let H : ∀ i : ℤ, X.cochain.X (i+1) →ₗ[R] Y.cochain.X i := fun i =>
      if hi : i = q then (by subst i; exact b) else 0
    have hrow (i : ℤ) (x : X.cochain.X i) (hi : i=q) :
        G.app i x = H i (X.cochain.d i x) := by
      subst i
      simpa only [H,dif_pos rfl] using hb x
    refine ⟨H,?_⟩
    intro i x
    change G.app (i+1) x - 0 =
      Y.cochain.d i (H i x) + H (i+1) (X.cochain.d (i+1) x)
    rw [sub_zero,actualNativeSparseChainDiff_zero31 Y q hY,zero_add]
    by_cases hi : i+1=q
    · exact hrow (i+1) x hi
    · letI := hY (i+1) hi
      exact Subsingleton.elim _ _

#print axioms ActualNativeSparseChainRowBoundary31
#print axioms actualNativeSparseChain_nativeNull_iff_rowBoundary31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
