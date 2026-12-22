import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Closed image by the elementary Mittag-Leffler argument

Decreasing kernels with an open submodule in common eventually
stabilize (proved on finite jets in the application). Hence an
approximate lift at each order can be replaced by a compatible
family of approximate lifts. No compact topology on the field is used.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment

namespace Filtered
variable {R X Y : Type*} [Ring R] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

def Complete (F : ℕ → Submodule R X) : Prop :=
  ∀ x : ℕ → X, (∀ n, x (n+1)-x n ∈ F n) → ∃ z, ∀ n, z-x n ∈ F n

def Small (F : ℕ → Submodule R X) : Prop :=
  ∀ n (U : ℕ → Submodule R X), Antitone U → (∀ m, F n ≤ U m) →
    ∃ N, ∀ m, N ≤ m → U N ≤ U m

theorem stable {F : ℕ → Submodule R X} (anti : Antitone F) {x : ℕ → X}
    (step : ∀ n, x (n+1)-x n ∈ F n) {n m : ℕ} (le : n ≤ m) :
    x m - x n ∈ F n := by
  induction m,le using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have e := (F n).add_mem (anti h (step m)) ih
    simpa only [sub_add_sub_cancel] using e

section
variable {F : ℕ → Submodule R X} {G : ℕ → Submodule R Y}
  {f : X →ₗ[R] Y} {y : Y}

def Good (F : ℕ → Submodule R X) (G : ℕ → Submodule R Y) (f : X →ₗ[R] Y)
    (y : Y) (n : ℕ) (x : X) : Prop :=
  ∀ m : ℕ, ∃ z, f z-y ∈ G m ∧ z-x ∈ F n

theorem liftStep (small : Small F) (anti : Antitone G)
    {n : ℕ} {x : X} (h : Good F G f y n x) :
    ∃ z, Good F G f y (n+1) z ∧ z-x ∈ F n := by
  let U : ℕ → Submodule R X := fun m => F (n+1) ⊔ (G m).comap f
  have a : Antitone U := fun _ _ h' => sup_le_sup_left (Submodule.comap_mono (anti h')) _
  obtain ⟨N,hN⟩ := small (n+1) U a fun _ => le_sup_left
  obtain ⟨z,hz,he⟩ := h N
  refine ⟨z,?_,he⟩
  intro m
  rcases le_total m N with l|l
  · exact ⟨z,anti l hz,by simp⟩
  obtain ⟨v,hv,_⟩ := h m
  have e : v-z ∈ U N := by
    apply (le_sup_right : (G N).comap f ≤ U N)
    rw [Submodule.mem_comap,map_sub]
    simpa only [sub_sub_sub_cancel_right] using (G N).sub_mem (anti l hv) hz
  obtain ⟨p,hp,q,hq,hpq⟩ := Submodule.mem_sup.mp (hN m l e)
  refine ⟨z+p,?_,by simpa using hp⟩
  have t : z+p=v-q := by rw [eq_sub_iff_add_eq,add_assoc,hpq,add_sub_cancel]
  rw [t,map_sub,sub_right_comm]
  exact (G m).sub_mem hv hq

theorem sequence (small : Small F) (anti : Antitone G)
    {x : X} (h : Good F G f y 0 x) :
    ∃ u : ℕ → X, (∀ n, u (n+1)-u n ∈ F n) ∧ (∀ n, Good F G f y n (u n)) := by
  classical
  let step (n : ℕ) (z : {z // Good F G f y n z}) :=
    Classical.choose (liftStep small anti z.property)
  have data (n) (z : {z // Good F G f y n z}) :
      Good F G f y (n+1) (step n z) ∧ step n z-z.val ∈ F n :=
    Classical.choose_spec (liftStep small anti z.property)
  let u : ∀ n, {z // Good F G f y n z} :=
    Nat.rec ⟨x,h⟩ (fun n z => ⟨step n z,(data n z).1⟩)
  exact ⟨fun n => (u n).val,fun n => (data n (u n)).2,fun n => (u n).property⟩

theorem closed_image (complete : Complete F) (small : Small F) (base : F 0 = ⊤)
    (anti : Antitone G) (sep : ∀ z, (∀ n, z ∈ G n) → z = 0)
    (filt : ∀ n x, x ∈ F n → f x ∈ G n)
    (ap : ∀ n, ∃ z, f z-y ∈ G n) : ∃ x, f x=y := by
  have g : Good F G f y 0 0 := by
    intro m
    obtain ⟨z,hz⟩ := ap m
    exact ⟨z,hz,by simp [base]⟩
  obtain ⟨u,step,gu⟩ := sequence small anti g
  obtain ⟨x,hx⟩ := complete u step
  refine ⟨x,sub_eq_zero.mp (sep _ ?_)⟩
  intro n
  obtain ⟨z,hz,he⟩ := gu n n
  have d : x-z ∈ F n := by
    simpa only [sub_sub_sub_cancel_right] using (F n).sub_mem (hx n) he
  have e := filt n _ d
  rw [map_sub] at e
  simpa only [sub_add_sub_cancel] using (G n).add_mem e hz

end
end Filtered

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
