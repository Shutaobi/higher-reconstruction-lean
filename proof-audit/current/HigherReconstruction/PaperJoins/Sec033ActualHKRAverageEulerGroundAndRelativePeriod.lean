import HigherReconstruction.HHAngularAxisSigns
import HigherReconstruction.ContactHKREuler

/-! Remark3.3 literal first HKR average: without an Euler-axis the true
coordinate operators are linear over the actual Laurent period. With an
Euler axis, the average on all-zero Laurent exponents vanishes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open Finset
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
variable (P : Palette k I)
set_option maxHeartbeats 1100000

omit [DecidableEq I] [Fintype I] in
/-- No Euler-axis colour: express the literal colour map as some composed
with its actual exterior labels, then specialize the frozen native
normalized_shift / average_shift identities. -/
private theorem actual_pure_labels33 (c : Fin n → Option I) (hc : ∀ i,c i ≠ none) :
    ∃ a : Fin n → I, c = some ∘ a := by
  have he (i : Fin n) : ∃ a : I, some a = c i := by
    cases e : c i with
    | none => exact (hc i e).elim
    | some x => exact ⟨x,rfl⟩
  choose a ha using he
  exact ⟨a,funext fun i => (ha i).symm⟩

theorem actual_ordered_without_euler_period33 (c : Fin n → Option I) (hc : ∀ i,c i ≠ none)
    (r : Fin n → ℤ) (x : Fin n → Exterior k I) :
    signedOrder P c (letterTensor (fun i => period k (r i) • x i)) =
      period k (∑ i,r i) • signedOrder P c (letterTensor x) := by
  obtain ⟨a,e⟩ := actual_pure_labels33 c hc
  rw [e]
  exact normalized_shift P a x r

theorem actual_average_without_euler_period33 (c : Fin n → Option I) (hc : ∀ i,c i ≠ none)
    (r : Fin n → ℤ) (x : Fin n → Exterior k I) :
    average P c (letterTensor (fun i => period k (r i) • x i)) =
      period k (∑ i,r i) • average P c (letterTensor x) := by
  obtain ⟨a,e⟩ := actual_pure_labels33 c hc
  rw [e]
  exact average_shift P a x r

private theorem actual_ordered_with_euler_ground33 (c : Fin n → Option I) (hc : ∃ i,c i=none)
    (w : Fin n → P.S) : signedOrder P c (letterTensor (fun i => P.basic (w i,0))) = 0 := by
  obtain ⟨i,hi⟩ := hc
  rw [ordered_apply]
  apply List.prod_eq_zero
  apply List.mem_ofFn.mpr
  refine ⟨i,?_⟩
  rw [hi,signedRead_raw P _ _ _ _ (grade_basic P (w i,0)),trueRead,reducedEuler_norm,euler_basis]
  simp

theorem actual_average_with_euler_ground33 (c : Fin n → Option I) (hc : ∃ i,c i=none)
    (w : Fin n → P.S) : average P c (letterTensor (fun i => P.basic (w i,0))) = 0 := by
  obtain ⟨i,hi⟩ := hc
  rw [average,LinearMap.smul_apply,LinearMap.sum_apply]
  have h (e : Equiv.Perm (Fin n)) :
      signedOrder P (c ∘ e) (letterTensor (fun i => P.basic (w i,0)))=0 :=
    actual_ordered_with_euler_ground33 P (c ∘ e) ⟨e.symm i,by simpa [Function.comp_def] using hi⟩ w
  simp [h]

#print axioms actual_average_without_euler_period33
#print axioms actual_average_with_euler_ground33
end HigherReconstruction.ContactFormal.HKR.CF
