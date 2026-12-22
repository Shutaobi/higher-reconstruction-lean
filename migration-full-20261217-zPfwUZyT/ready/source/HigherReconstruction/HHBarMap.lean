import HigherReconstruction.BarNormalizedDefect

/-!
# §4 (4.2): normalized cochains and the actual arity diagonal

The suspended spaces have homogeneous bases including the suspended unit.
No product-preservation hypothesis on the unary map is used.
-/
namespace HigherReconstruction.HHBarMap

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked

variable {k A B V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem ext_word {φ ψ : Words k A →ₗ[k] V}
    (h : ∀ w : List A, φ (word w) = ψ (word w)) : φ = ψ := by
  apply Finsupp.lhom_ext
  intro i r
  have e : (MonoidAlgebra.single i r : Words k A) = r • word (FreeMonoid.toList i) := by
    unfold word
    have hi : FreeMonoid.ofList (FreeMonoid.toList i) = i := rfl
    rw [hi, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  change φ (MonoidAlgebra.single i r) = ψ (MonoidAlgebra.single i r)
  rw [e, map_smul, map_smul, h]

/-- Kills the unary unit as well as every longer degenerate word.
It does *not* kill the empty word. -/
def cochains (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    (g : A → ℤ) (u : A) (p : ℤ) : Submodule k (Words k A →ₗ[k] V) where
  carrier := {φ | ∀ w : List A, (u ∈ w ∨ degree g w ≠ -p) → φ (word w) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro φ ψ hφ hψ w hw
    simp only [LinearMap.add_apply, hφ w hw, hψ w hw, add_zero]
  smul_mem' := by
    intro a φ hφ w hw
    simp only [LinearMap.smul_apply, hφ w hw, smul_zero]

theorem mem_cochains {g : A → ℤ} {u : A} {p : ℤ} {φ : Words k A →ₗ[k] V} :
    φ ∈ cochains k V g u p ↔ ∀ w : List A, (u ∈ w ∨ degree g w ≠ -p) → φ (word w) = 0 :=
  Iff.rfl

def Fil (n : ℕ) (φ : Words k A →ₗ[k] V) : Prop :=
  ∀ w : List A, w.length < n → φ (word w) = 0

theorem Fil.kill {n : ℕ} {φ : Words k A →ₗ[k] V} (h : Fil n φ)
    {x : Words k A} (hx : x ∈ Short k A n) : φ x = 0 :=
  linear_kill φ (P := fun w => w.length < n) h hx

theorem Fil.mono {n m : ℕ} {φ : Words k A →ₗ[k] V} (h : Fil n φ)
    (le : m ≤ n) : Fil m φ :=
  fun w hw => h w (lt_of_lt_of_le hw le)

theorem finite_arity {g : A → ℤ} {u : A} {p : ℤ} (neg : ∀ a, g a ≤ -1)
    {φ : Words k A →ₗ[k] V} (hφ : φ ∈ cochains k V g u p) (w : List A)
    (long : p < w.length) : φ (word w) = 0 := by
  have h := degree_le_length g neg w
  exact mem_cochains.mp hφ w (.inr (by omega))

theorem Fil.vanish {g : A → ℤ} {u : A} {p : ℤ} (neg : ∀ a, g a ≤ -1)
    {φ : Words k A →ₗ[k] V} (hφ : φ ∈ cochains k V g u p)
    {n : ℕ} (h : Fil n φ) (long : p < n) : φ = 0 := by
  apply ext_word
  intro w
  by_cases e : w.length < n
  · exact h w e
  · exact finite_arity neg hφ w (by omega)

noncomputable def unary (f : List A → Letters k B) : Letters k A →ₗ[k] Letters k B :=
  Finsupp.linearCombination k fun a => f [a]

@[simp] theorem unary_single (f : List A → Letters k B) (a : A) :
    unary f (Finsupp.single a 1) = f [a] := by
  simp [unary]

def Graded (g : A → ℤ) (h : B → ℤ) (f : List A → Letters k B) : Prop :=
  ∀ w, w ≠ [] → ∀ a ∈ (f w).support, h a = degree g w

structure Strict (u : A) (v : B) (f : List A → Letters k B) : Prop where
  unit : f [u] = Finsupp.single v 1
  higher : Normalized u f

theorem pull_mem {f : List A → Letters k B} {g : A → ℤ} {h : B → ℤ}
    {u : A} {v : B} {p : ℤ} (gr : Graded g h f) (st : Strict u v f)
    {φ : Words k B →ₗ[k] V} (hφ : φ ∈ cochains k V h v p) :
    φ.comp (expand f) ∈ cochains k V g u p := by
  apply mem_cochains.mpr
  intro w hw
  rw [LinearMap.comp_apply]
  rcases hw with hw | hw
  · by_cases len : 2 ≤ w.length
    · exact linear_kill φ (P := fun z => v ∈ z ∧ 2 ≤ z.length)
        (fun z hz => mem_cochains.mp hφ z (.inl hz.1))
        (expand_preserves_degenerate f st.higher st.unit (supported_word ⟨hw, len⟩))
    · have pos := List.length_pos_of_mem hw
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show w.length = 1 by omega)
      have ha : u = a := List.mem_singleton.mp hw
      subst a
      rw [expand_singleton, st.unit, letter_single, one_smul]
      exact mem_cochains.mp hφ _ (.inl (by simp))
  · exact linear_kill φ (P := fun z => degree h z = degree g w)
      (fun z hz => mem_cochains.mp hφ z (.inr (by rwa [hz])))
      (expand_word_grade f g h gr w)

noncomputable def pull {f : List A → Letters k B} {g : A → ℤ} {h : B → ℤ}
    {u : A} {v : B} (gr : Graded g h f) (st : Strict u v f) (p : ℤ) :
    cochains k V h v p →ₗ[k] cochains k V g u p :=
  (LinearMap.lcomp k V (expand f)).restrict fun _ hφ => pull_mem gr st hφ

@[simp] theorem pull_apply {f : List A → Letters k B} {g : A → ℤ} {h : B → ℤ}
    {u : A} {v : B} (gr : Graded g h f) (st : Strict u v f) (p : ℤ)
    (φ : cochains k V h v p) : (pull gr st p φ).val = φ.val.comp (expand f) := rfl

theorem Fil.pre_diagonal {n : ℕ} {φ : Words k B →ₗ[k] V} (hφ : Fil n φ)
    (t : Letters k A →ₗ[k] Letters k B) : Fil n (φ.comp (diagonal t).toLinearMap) :=
  fun w hw => hφ.kill (diagonal_short t (word_short w hw))

theorem diagonal_layer (f : List A → Letters k B)
    {n : ℕ} {φ : Words k B →ₗ[k] V} (hφ : Fil n φ) {x : Words k A}
    (hx : x ∈ Short k A (n+1)) :
    φ (expand f x) = φ (diagonal (unary f) x) := by
  have he := hφ.kill (expand_error_lowers f (unary f) (fun a => (unary_single f a).symm) hx)
  rwa [map_sub, sub_eq_zero] at he

theorem Fil.pre_expand {n : ℕ} {φ : Words k B →ₗ[k] V} (hφ : Fil n φ)
    (f : List A → Letters k B) : Fil n (φ.comp (expand f)) := by
  intro w hw
  rw [LinearMap.comp_apply, diagonal_layer f hφ (word_short w (by omega))]
  exact hφ.pre_diagonal (unary f) w hw

theorem associated_graded (f : List A → Letters k B)
    {n : ℕ} {φ : Words k B →ₗ[k] V} (hφ : Fil n φ) :
    Fil (n+1) (φ.comp (expand f) - φ.comp (diagonal (unary f)).toLinearMap) := by
  intro w hw
  exact sub_eq_zero.mpr (diagonal_layer f hφ (word_short w hw))

theorem parity_expand {f : List A → Letters k B} {g : A → ℤ} {h : B → ℤ}
    (gr : Graded g h f) : (parity h).comp (expand f) = (expand f).comp (parity g) :=
  parity_natural f g h gr

end HigherReconstruction.HHBarMap
