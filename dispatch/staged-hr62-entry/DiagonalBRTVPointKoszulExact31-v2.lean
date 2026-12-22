import HigherReconstruction.CompletedPureKoszul
import HigherReconstruction.DiagonalBRTVRegular

/-! Exactness of the pure coordinate Koszul contraction over the original
power-series ring P; this is not the separate diagonal 1−s,z−y complex.
The generic last-axis exactness theorem is applied to each actual
coordinate-prefix ideal. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.PointKoszulExact31
open MvPowerSeries FormalDiagonalHessian FormalCoordinateErasure
open CompletedDiagonalOperators KoszulExteriorCone KoszulFiniteExtension
open ExteriorCoordinates DiagonalMixed
open CompletedPureKoszul (selected selected_empty selected_all selected_step new_not_selected)
universe u
variable {k I : Type u} [Field k] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem prefix_empty31 : coordinateIdeal (R:=k) (∅ : Finset I) = ⊥ := by
  simp [coordinateIdeal]

omit [Fintype I] in
private theorem prefix_insert31 (S : Finset I) (i : I) :
    coordinateIdeal (R:=k) (insert i S) = coordinateIdeal (R:=k) S ⊔ Ideal.span {X i} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rcases Finset.mem_insert.mp (show j ∈ insert i S from hj) with rfl | hj
    · exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    · exact Submodule.mem_sup_left (Ideal.subset_span ⟨j,hj,rfl⟩)
  · apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact Ideal.subset_span ⟨j,Finset.mem_insert_of_mem hj,rfl⟩
    · apply Ideal.span_le.mpr
      intro x hx
      have h : x = (X i : P k I) := Set.mem_singleton_iff.mp hx
      subst x
      exact Ideal.subset_span ⟨i,Finset.mem_insert_self _ _,rfl⟩

private def weights31 {m n : ℕ} (e : I ≃ Fin n) (h : m ≤ n) (j : Fin m) : P k I :=
  X (e.symm (j.castLE h))

omit [Fintype I] [DecidableEq I] in
private theorem weights_restrict31 {m n : ℕ} (e : I ≃ Fin n) (h : m+1 ≤ n)
    (j : Fin m) :
    weights31 (k:=k) e h j.castSucc = weights31 e (Nat.le_of_succ_le h) j := rfl

omit [Fintype I] [DecidableEq I] in
private theorem weights_last31 {m n : ℕ} (e : I ≃ Fin n) (h : m+1 ≤ n) :
    weights31 (k:=k) e h (Fin.last m) = X (e.symm ⟨m,h⟩) := rfl

private theorem partial_exact31 {n : ℕ} (e : I ≃ Fin n) (m : ℕ) (h : m ≤ n) :
    ExactIn (dot (weights31 (k:=k) e h)) (coordinateIdeal (R:=k) (selected e m)) := by
  induction m with
  | zero =>
    rw [selected_empty, prefix_empty31]
    exact exact_zero_rank _
  | succ m ih =>
    have hr : ∀ x : P k I, weights31 (k:=k) e h (Fin.last m) * x ∈
        coordinateIdeal (R:=k) (selected e m) → x ∈ coordinateIdeal (R:=k) (selected e m) := by
      intro x hx
      rw [weights_last31] at hx
      exact coordinate_succ (selected e m) (e.symm ⟨m,h⟩) (new_not_selected e h) x hx
    have hw : (fun j : Fin m => weights31 (k:=k) e h j.castSucc) =
        weights31 e (Nat.le_of_succ_le h) := funext (weights_restrict31 e h)
    have hh := exact_fin_step (weights31 (k:=k) e h) (coordinateIdeal (R:=k) (selected e m))
      (by rw [hw]; exact ih (Nat.le_of_succ_le h)) hr
    rw [selected_step e h, prefix_insert31]
    simpa only [weights_last31] using hh

theorem pointAmbientCoordinateExact31 :
    ExactIn (rowAll (fun i : I => (X i : P k I))) (IsLocalRing.maximalIdeal (P k I)) := by
  let e := Fintype.equivFin I
  let n := Fintype.card I
  have hw : weights31 (k:=k) e (le_refl n) = (fun i : Fin n => (X (e.symm i) : P k I)) :=
    funext (fun _ => rfl)
  have h₀ := partial_exact31 (k:=k) e n (le_refl n)
  rw [hw, selected_all, coordinate_max k I] at h₀
  have h₁ := exact_congr (piCongr (P k I) e.symm) _ _ h₀
  rw [dot_congr] at h₁
  exact h₁

#print axioms pointAmbientCoordinateExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.PointKoszulExact31
end
