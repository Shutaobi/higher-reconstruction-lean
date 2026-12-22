import HigherReconstruction.ContactBarCoderivationLog
import HigherReconstruction.ContactBarTriangular
import HigherReconstruction.BarTriangular

/-! Assemble the local logarithms into a single endomorphism and
derive the coderivation law on actual deconcatenating bar words. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog
open Finset
open scoped TensorProduct

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

omit [CharZero k] in
theorem logAt_extend (N : Module.End k V) (x : V) (q r : ℕ) (e : q ≤ r)
    (hx : ∀ i, q < i → (N^i) x = 0) :
    logAt N q x = logAt N r x := by
  simp only [logAt,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_subset (range_mono (by omega))
  intro j _ hj
  rw [mem_range] at hj
  rw [hx j (by omega),smul_zero]

def localBound (N : Module.End k V) (nil : LocallyNilpotent N) (x : V) : ℕ :=
  Classical.choose (nil x)

omit [CharZero k] in
theorem localBound_spec (N : Module.End k V) (nil : LocallyNilpotent N) (x : V) :
    ∀ i, localBound N nil x < i → (N^i) x = 0 :=
  Classical.choose_spec (nil x)

def assembledLogFun (N : Module.End k V) (nil : LocallyNilpotent N) (x : V) : V :=
  logAt N (localBound N nil x) x

omit [CharZero k] in
theorem assembledLogFun_eq (N : Module.End k V) (nil : LocallyNilpotent N) (x : V)
    (r : ℕ) (hr : localBound N nil x ≤ r) :
    assembledLogFun N nil x = logAt N r x :=
  logAt_extend N x _ _ hr (localBound_spec N nil x)

def logarithm (N : Module.End k V) (nil : LocallyNilpotent N) : Module.End k V where
  toFun := assembledLogFun N nil
  map_add' x y := by
    let r := max (localBound N nil (x+y)) (max (localBound N nil x) (localBound N nil y))
    rw [assembledLogFun_eq N nil (x+y) r (le_max_left _ _),
      assembledLogFun_eq N nil x r ((le_max_left _ _).trans (le_max_right _ _)),
      assembledLogFun_eq N nil y r ((le_max_right _ _).trans (le_max_right _ _)),map_add]
  map_smul' a x := by
    let r := max (localBound N nil (a • x)) (localBound N nil x)
    rw [assembledLogFun_eq N nil (a • x) r (le_max_left _ _),
      assembledLogFun_eq N nil x r (le_max_right _ _),map_smul]
    rfl

omit [CharZero k] in
theorem logarithm_eq (N : Module.End k V) (nil : LocallyNilpotent N) (x : V)
    (r : ℕ) (hr : localBound N nil x ≤ r) : logarithm N nil x = logAt N r x :=
  assembledLogFun_eq N nil x r hr

omit [CharZero k] in
theorem tensor_log_local (N : Module.End k V) (nil : LocallyNilpotent N)
    (y : V ⊗[k] V) :
    ∃ q : ℕ, ∀ r ≥ q,
      (TensorProduct.map (logarithm N nil) (1 : Module.End k V) y = TensorProduct.map (logAt N r) (1 : Module.End k V) y) ∧
      (TensorProduct.map (1 : Module.End k V) (logarithm N nil) y = TensorProduct.map (1 : Module.End k V) (logAt N r) y) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0,fun r _ => by simp⟩
  | tmul x y =>
    refine ⟨max (localBound N nil x) (localBound N nil y),?_⟩
    intro r h
    simp only [TensorProduct.map_tmul]
    rw [logarithm_eq N nil x r ((le_max_left _ _).trans h),
      logarithm_eq N nil y r ((le_max_right _ _).trans h)]
    exact ⟨rfl,rfl⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨max a b,?_⟩
    intro r h
    obtain ⟨h1,h2⟩ := ha r ((le_max_left _ _).trans h)
    obtain ⟨h3,h4⟩ := hb r ((le_max_right _ _).trans h)
    simp only [map_add]
    rw [h1,h2,h3,h4]
    exact ⟨rfl,rfl⟩

theorem logarithm_coderivation (Δ : V →ₗ[k] V ⊗[k] V) (N : Module.End k V)
    (hg : ∀ x, Δ ((1+N) x) = TensorProduct.map (1+N) (1+N) (Δ x))
    (nil : LocallyNilpotent N) (x : V) :
    Δ (logarithm N nil x) =
      TensorProduct.map (logarithm N nil) 1 (Δ x) + TensorProduct.map 1 (logarithm N nil) (Δ x) := by
  obtain ⟨a,ha⟩ := log_coderivation_local Δ N hg nil x
  obtain ⟨b,hb⟩ := tensor_log_local N nil (Δ x)
  let r := max (localBound N nil x) (max a b)
  obtain ⟨h1,h2⟩ := hb r ((le_max_right _ _).trans (le_max_right _ _))
  rw [logarithm_eq N nil x r (le_max_left _ _),h1,h2]
  exact ha r ((le_max_left _ _).trans (le_max_right _ _))

open HigherReconstruction.BarTriangular
variable {B : Type*}

theorem normalized_bar_log (G : Module.End k (Words k B)) (e : B → ℕ) (l : ℕ)
    (he : ∀ i, e i ≤ l) (hg : ∀ x, deconcat (G x) = TensorProduct.map G G (deconcat x))
    (ht : Triangular (G - 1) e) :
    let nil : LocallyNilpotent (G - 1) := triangular_locally_nilpotent (G-1) e l he ht
    let L := logarithm (G - 1) nil
    ∀ x, deconcat (L x) = TensorProduct.map L 1 (deconcat x) + TensorProduct.map 1 L (deconcat x) := by
  dsimp only
  apply logarithm_coderivation
  intro x
  have h : 1 + (G - 1) = G := by abel
  rw [h]
  exact hg x

#print axioms logarithm_coderivation
#print axioms normalized_bar_log
end HigherReconstruction.ContactFormal.BarLog
