import HigherReconstruction.DiagonalJointPack

/-!
# Completeness in arity without a convergence assumption

Each input tensor has finite support. All limits are given by eventual
values on actual words, including the empty word. No boundedness on
the internal degrees of letters is required.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open scoped TensorProduct
variable {k A B : Type*} [Field k] {g : A → ℤ} {h : B → ℤ} {p q r : ℤ}
variable {X : AlgebraBar k g} {Y : AlgebraBar k h}
namespace Arity
variable {n m : ℕ} {D E G F : Words k A →ₗ[k] Words k B}

variable (u : ℕ → Op k A)
    (step : ∀ n, Fil n (u (n+1)-u n))

include step in
theorem stable (l : n ≤ m) (w : List A) (hw : w.length < n) :
    u m (word w) = u n (word w) := by
  induction m,l using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h := step m w (by omega)
    exact (sub_eq_zero.mp h).trans ih

include step in
theorem limit (a : ∀ n, Form g p (u n)) :
    ∃ z : Op k A, Form g p z ∧ ∀ n, Fil n (z-u n) := by
  let c := fun (w : List A) => read (u (w.length+1)) w
  have hc : ArrayGraded g p c := fun w => (a _).read_grade w
  refine ⟨pack g p c,pack_form hc,?_⟩
  intro n
  apply form_detected ((pack_form hc).sub (a n))
  intro w hw
  rw [LinearMap.comp_apply,LinearMap.sub_apply,map_sub]
  apply sub_eq_zero.mpr
  exact (congrFun (pack_read g p c) w).trans (congrArg corestrict
    (stable u step (show w.length+1 ≤ n by omega) w (by omega)).symm)

theorem approximate (g : A → ℤ) (p : ℤ) (P : ℕ → Op k A → Prop)
    (start : P 0 0)
    (advance : ∀ (n : ℕ) (x : Op k A), Form g p x → P n x →
      ∃ y : Op k A, Form g p y ∧ Fil n y ∧ P (n+1) (x+y)) :
    ∃ z : Op k A, Form g p z ∧ ∀ n, ∃ x : Op k A, P n x ∧ Fil n (z-x) := by
  let T := fun n => {x : Op k A // Form g p x ∧ P n x}
  let go := fun (n : ℕ) (x : T n) => advance n x.val x.property.1 x.property.2
  let seq : ∀ n, T n := Nat.rec (motive := T)
    ⟨0,Submodule.zero_mem (forms k g p),start⟩
    (fun n x => ⟨x.val+(go n x).choose,
      Submodule.add_mem (forms k g p) x.property.1 (go n x).choose_spec.1,
      (go n x).choose_spec.2.2⟩)
  have diff : ∀ n, Fil n ((seq (n+1)).val - (seq n).val) := by
    intro n
    change Fil n ((seq n).val + (go n (seq n)).choose - (seq n).val)
    rw [add_sub_cancel_left]
    exact (go n (seq n)).choose_spec.2.1
  obtain ⟨z,hz,f⟩ := limit (fun n => (seq n).val) diff (fun n => (seq n).property.1)
  exact ⟨z,hz,fun n => ⟨(seq n).val,(seq n).property.2,f n⟩⟩

#print axioms limit
#print axioms approximate
end Arity
end HigherReconstruction.Characteristic
end
