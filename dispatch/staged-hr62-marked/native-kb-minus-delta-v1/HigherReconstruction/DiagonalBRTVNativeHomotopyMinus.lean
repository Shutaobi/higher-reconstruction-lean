import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy

/-! Exact reindexing from the genuine native K^b homotopy to the
homogeneous degree -1 Hom entry of the same bounded complexes. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeMinus
open DiagonalTower (Chain)
open NativeHomotopy (NativeHomotopic)
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

private theorem next_target (i : ℤ) : target i (-1) + 1 = i := by
  rw [target_eq]
  omega

private theorem target_next (i : ℤ) : target (i+1) (-1) = i := by
  rw [target_eq]
  omega

def fromHomotopy (H : ∀ i, A.cochain.X (i+1) →ₗ[R] B.cochain.X i) :
    Homogeneous A B (-1) := fun i =>
  (H (target i (-1))).comp (castComponent A (next_target i).symm)

private theorem cast_homotopy (H : ∀ i, A.cochain.X (i+1) →ₗ[R] B.cochain.X i)
    {i j : ℤ} (e : i = j) (x : A.cochain.X (j+1)) :
    castComponent B e (H i (castComponent A (congrArg (fun z : ℤ => z+1) e).symm x)) =
      H j x := by
  cases e
  rfl

theorem fromHomotopy_succ (H : ∀ i, A.cochain.X (i+1) →ₗ[R] B.cochain.X i)
    (i : ℤ) (x : A.cochain.X (i+1)) :
    castComponent B (target_next i) (fromHomotopy H (i+1) x) = H i x :=
  cast_homotopy H (target_next i) x

private theorem differential_cast {i j : ℤ} (e : i = j) (x : B.cochain.X i) :
    B.cochain.d j (castComponent B e x) =
      castComponent B (congrArg (fun z : ℤ => z+1) e) (B.cochain.d i x) := by
  cases e
  rfl

theorem delta_fromHomotopy (f g : Chain A.cochain B.cochain)
    (H : ∀ i, A.cochain.X (i+1) →ₗ[R] B.cochain.X i)
    (hH : ∀ i x, f.app (i+1) x - g.app (i+1) x =
      B.cochain.d i (H i x) + H (i+1) (A.cochain.d (i+1) x)) :
    delta (-1) (fromHomotopy H) = f.app - g.app := by
  funext i
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, j+1 = i := ⟨i-1, by omega⟩
  apply LinearMap.ext
  intro x
  change
    castComponent B (next_target (j+1)) (B.cochain.d (target (j+1) (-1))
        (fromHomotopy H (j+1) x)) -
      (-1 : R) • castComponent B (target_next (j+1))
        (fromHomotopy H (j+1+1) (A.cochain.d (j+1) x)) =
      f.app (j+1) x - g.app (j+1) x
  rw [neg_one_smul, sub_neg_eq_add]
  calc
    _ = B.cochain.d j (castComponent B (target_next j) (fromHomotopy H (j+1) x)) +
        castComponent B (target_next (j+1))
          (fromHomotopy H (j+1+1) (A.cochain.d (j+1) x)) := by
      rw [differential_cast (target_next j)]
    _ = _ := by
      rw [fromHomotopy_succ, fromHomotopy_succ]
      exact (hH j x).symm

theorem nativeHomotopic_has_delta {f g : Chain A.cochain B.cochain}
    (h : NativeHomotopic (A:=A) (B:=B) f g) :
    ∃ H : Homogeneous A B (-1), delta (-1) H = f.app - g.app := by
  obtain ⟨H, hH⟩ := h
  exact ⟨fromHomotopy H, delta_fromHomotopy f g H hH⟩

#print axioms fromHomotopy_succ
#print axioms delta_fromHomotopy
#print axioms nativeHomotopic_has_delta
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeMinus
end
