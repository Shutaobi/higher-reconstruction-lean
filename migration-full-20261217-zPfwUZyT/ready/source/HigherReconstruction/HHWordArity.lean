import HigherReconstruction.HHArityElimination
import HigherReconstruction.HHBarMap

/-!
# Eq. (4.2): the split filtration on actual normalized tensor-word cochains

Each graded layer below is a submodule of normalized cochains supported at
exactly one arity. Projection is precomposition by the basis mask; inclusion
does not require a choice of representatives. We never pass to a direct sum
of all cochains over all degrees.
-/

namespace HigherReconstruction.HHArityCone
open BarTriangular BarCoderivation BarMarked BarVariation HHBarMap

noncomputable section

namespace Word
variable {k A B V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {g : A → ℤ} {h : B → ℤ} {u : A} {v : B} {p : ℤ} {n : ℕ}

def mask (k A : Type*) [Field k] (n : ℕ) : Words k A →ₗ[k] Words k A :=
  Finsupp.linearCombination k fun w : FreeMonoid A =>
    if (FreeMonoid.toList w).length = n then word (FreeMonoid.toList w) else 0

@[simp] theorem mask_word (w : List A) :
    mask k A n (word w) = if w.length = n then word w else 0 := by
  change Finsupp.linearCombination k _ (Finsupp.single (FreeMonoid.ofList w) 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

/-- The original normalization, degree, and *exactly* n suspended inputs. -/
def layer (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    (g : A → ℤ) (u : A) (p : ℤ) (n : ℕ) : Submodule k (cochains k V g u p) where
  carrier := {φ | ∀ w : List A, w.length ≠ n → φ.val (word w) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro φ ψ hφ hψ w hw
    change φ.val (word w) + ψ.val (word w) = 0
    rw [hφ _ hw, hψ _ hw, add_zero]
  smul_mem' := by
    intro a φ hφ w hw
    change a • φ.val (word w) = 0
    rw [hφ _ hw, smul_zero]

theorem layer_zero (φ : layer k V g u p n) (w : List A) (hw : w.length ≠ n) :
    φ.val.val (word w) = 0 := φ.property w hw

theorem layer_fil (φ : layer k V g u p n) : Fil n φ.val.val :=
  fun w hw => layer_zero φ w (ne_of_lt hw)

theorem ext {φ ψ : layer k V g u p n}
    (e : ∀ w : List A, w.length = n → φ.val.val (word w) = ψ.val.val (word w)) :
    φ = ψ := by
  apply Subtype.ext
  apply Subtype.ext
  apply ext_word
  intro w
  by_cases h : w.length = n
  · exact e w h
  · rw [layer_zero φ _ h, layer_zero ψ _ h]

def project (n : ℕ) : cochains k V g u p →ₗ[k] layer k V g u p n where
  toFun φ := ⟨⟨φ.val.comp (mask k A n), by
    apply mem_cochains.mpr
    intro w hw
    rw [LinearMap.comp_apply, mask_word]
    split
    · exact mem_cochains.mp φ.property w hw
    · exact map_zero _⟩, by
    intro w hw
    change φ.val (mask k A n (word w)) = 0
    rw [mask_word, if_neg hw, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem project_word (φ : cochains k V g u p) (w : List A) :
    (project n φ).val.val (word w) = if w.length = n then φ.val (word w) else 0 := by
  change φ.val (mask k A n (word w)) = _
  rw [mask_word]
  split <;> simp

theorem project_retract (φ : layer k V g u p n) : project n φ.val = φ :=
  ext (fun w hw => by rw [project_word, if_pos hw])

theorem project_lower (φ : layer k V g u p n) (i : ℕ) (hi : i < n) :
    project i φ.val = 0 := by
  apply ext
  intro w hw
  rw [project_word, if_pos hw, layer_zero φ _ (by omega)]
  rfl

/-- The separating bound is proved, including p < 0 and the empty word in
degree zero. The arguments of g are suspended degrees, so neg means the
unsuspended algebra is nonpositive. -/
def axis (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    (g : A → ℤ) (u : A) (neg : ∀ a, g a ≤ -1) (p : ℤ) :
    Axis (cochains k V g u p) where
  G n := ↥(layer k V g u p n)
  cut n := (project n).toAddMonoidHom
  put n := (layer k V g u p n).subtype.toAddMonoidHom
  retract _ := project_retract
  lower _ := project_lower
  bound := p.toNat
  separate φ hφ := by
    apply Subtype.ext
    apply ext_word
    intro w
    by_cases hw : w.length ≤ p.toNat
    · have e : project w.length φ = 0 := hφ _ hw
      have ex := congrArg (fun t : layer k V g u p w.length => t.val.val (word w)) e
      change (project w.length φ).val.val (word w) = 0 at ex
      rw [project_word, if_pos rfl] at ex
      exact ex
    · exact finite_arity neg φ.property w (by omega)

theorem axis_fil (neg : ∀ a, g a ≤ -1) (φ : cochains k V g u p) :
    (axis k V g u neg p).Fil n φ ↔ Fil n φ.val := by
  constructor
  · intro h w hw
    have e : project w.length φ = 0 := h _ hw
    have ex := congrArg (fun t : layer k V g u p w.length => t.val.val (word w)) e
    change (project w.length φ).val.val (word w) = 0 at ex
    rw [project_word, if_pos rfl] at ex
    exact ex
  · intro h i hi
    change project i φ = 0
    apply ext
    intro w hw
    rw [project_word, if_pos hw, h _ (by omega)]
    rfl

theorem layer_long (neg : ∀ a, g a ≤ -1) (long : p < n) :
    Subsingleton (layer k V g u p n) := by
  refine ⟨fun φ ψ => ext ?_⟩
  intro w hw
  rw [finite_arity neg φ.val.property w (by omega), finite_arity neg ψ.val.property w (by omega)]

theorem diagonal_exact_length (f : Letters k A →ₗ[k] Letters k B) (w : List A) :
    diagonal f (word w) ∈ Supported k (fun z => z.length = w.length) := by
  rw [diagonal_word]
  exact product_length (fun a => f (Finsupp.single a 1)) w

/-- Equality as linear maps on all words, not only after evaluating at a
word of length n. Higher Taylor terms cannot affect the indicated layer. -/
theorem project_pull {f : List A → Letters k B} (gr : Graded g h f)
    (st : Strict u v f) (φ : layer k V h v p n) :
    (project n (pull gr st p φ.val)).val.val =
      φ.val.val.comp (diagonal (unary f)).toLinearMap := by
  apply ext_word
  intro w
  rw [project_word]
  by_cases hw : w.length = n
  · rw [if_pos hw, pull_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    exact diagonal_layer f (layer_fil φ) (word_short w (by omega))
  · rw [if_neg hw, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    exact (linear_kill φ.val.val (P := fun z => z.length = w.length)
      (fun z h => layer_zero φ z (by omega))
      (diagonal_exact_length (unary f) w)).symm

end Word
end
end HigherReconstruction.HHArityCone
