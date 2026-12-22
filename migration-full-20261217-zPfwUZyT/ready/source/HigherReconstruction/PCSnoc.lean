import HigherReconstruction.PCIdempotent

/-!
# Right vacuum operations for the actual h-word presentation

An arbitrary last letter lies in eΛ. Appending h replaces it with
its corner coefficient and a new terminal e. The inverse of the
corner map is used only as a linear map; no splitting of Λ is assumed.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HigherReconstruction.HAdjoin
open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarAdicProducts
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.PCTensor.Bar
open HigherReconstruction.PCTensor.Faces
open HigherReconstruction.CompletedBarAugmentedCone
open HigherReconstruction.CompletedBarFlatComplex
open HigherReconstruction.CompletedBarFiniteAdic
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] (R : Type u) {Λ : Type u}
  [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ] [Algebra R Λ] [IsScalarTower k R Λ]
  (X : Data k Λ)

local notation "T" => Term k R (N R X)
local notation "B" => Two k R (N R X) (M R X)
local notation "W" => Append.Term Λ B

def cut : Λ →ₗ[k] N R X where
  toFun a := ⟨a * X.e,by
    change a * X.e * X.e = a * X.e
    rw [mul_assoc,show X.e * X.e = X.e from X.words.he]⟩
  map_add' x y := Subtype.ext (add_mul x y X.e)
  map_smul' r x := Subtype.ext (smul_mul_assoc r x X.e)

def terminal (a : Λ) : M R X →ₗ[k] M R X where
  toFun y := ⟨y.val * a,by
    change X.e * (y.val * a) = y.val * a
    rw [← mul_assoc,fixesR]⟩
  map_add' x y := Subtype.ext (add_mul x.val y.val a)
  map_smul' r x := Subtype.ext (smul_mul_assoc r x.val a)

def close : M R X →ₗ[k] C R X where
  toFun y := ⟨y.val * X.e,by
    constructor
    · change y.val * X.e * X.e = y.val * X.e
      rw [mul_assoc,show X.e * X.e = X.e from X.words.he]
    · change X.e * (y.val * X.e) = y.val * X.e
      rw [← mul_assoc,fixesR]⟩
  map_add' x y := Subtype.ext (add_mul x.val y.val X.e)
  map_smul' r x := Subtype.ext (smul_mul_assoc r x.val X.e)

theorem terminal_eR (y : M R X) : terminal R X y.val (eR R X) = y :=
  Subtype.ext (fixesR R X y)

theorem terminal_right (y : M R X) :
    close R X (terminal R X X.e y) = close R X y := by
  apply Subtype.ext
  change y.val * X.e * X.e = y.val * X.e
  rw [mul_assoc,show X.e * X.e = X.e from X.words.he]

variable (hc : Function.Bijective (scalar R X))

def get : M R X →ₗ[k] R :=
  ((coefficient R X hc).toLinearMap.restrictScalars k).comp (close R X)

theorem get_val (y : M R X) : (scalar R X (get R X hc y)).val = y.val * X.e :=
  congrArg Subtype.val (scalar_coefficient R X hc (close R X y))

theorem get_scalar (r : R) : get R X hc (r • eR R X) = r := by
  have he : close R X (r • eR R X) = scalar R X r := by
    apply Subtype.ext
    change (r • X.e) * X.e = r • X.e
    rw [smul_mul_assoc,show X.e * X.e = X.e from X.words.he]
  change coefficient R X hc (close R X (r • eR R X)) = r
  rw [he,coefficient_scalar]

def act (a : Λ) : ∀ n, W n →ₗ[k] W n
  | 0 => (LinearMap.mul k Λ).flip a
  | q+1 => (terminal R X a).lTensor (T q)

theorem act_zero (a z : Λ) : act R X a 0 z = z * a := rfl

theorem act_end (a : Λ) (q : ℕ) (x : T q) (y : M R X) :
    act R X a (q+1) (x ⊗ₜ[k] y) = x ⊗ₜ[k] terminal R X a y := rfl

def snoc : ∀ n, W n →ₗ[k] W (n+1)
  | 0 => (TensorProduct.mk k (N R X) (M R X)).flip (eR R X) |>.comp (cut R X)
  | q+1 => ((TensorProduct.mk k (T (q+1)) (M R X)).flip (eR R X)).comp
      ((get R X hc).lTensor (T q))

theorem snoc_zero (a : Λ) : snoc R X hc 0 a = cut R X a ⊗ₜ[k] eR R X := rfl

theorem snoc_end (q : ℕ) (x : T q) (y : M R X) :
    snoc R X hc (q+1) (x ⊗ₜ[k] y) = x ⊗ₜ[k] get R X hc y ⊗ₜ[k] eR R X := rfl

theorem act_snoc (n : ℕ) (z : W n) :
    act R X X.e (n+1) (snoc R X hc n z) = snoc R X hc n z := by
  have he : terminal R X X.e (eR R X) = eR R X := Subtype.ext X.words.he
  cases n with
  | zero => rw [snoc_zero,act_end,he]
  | succ q =>
    change B q at z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul x y => rw [snoc_end,act_end,he]

theorem snoc_act (n : ℕ) (z : W n) :
    snoc R X hc n (act R X X.e n z) = snoc R X hc n z := by
  cases n with
  | zero =>
    change Λ at z
    have he : cut R X (z * X.e) = cut R X z := by
      apply Subtype.ext
      change z * X.e * X.e = z * X.e
      rw [mul_assoc,show X.e * X.e = X.e from X.words.he]
    rw [act_zero,snoc_zero,snoc_zero,he]
  | succ q =>
    change B q at z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul x y =>
      have he : get R X hc (terminal R X X.e y) = get R X hc y := by
        simp only [get,LinearMap.comp_apply,terminal_right]
      rw [act_end,snoc_end,snoc_end,he]

#print axioms get_val
#print axioms get_scalar
#print axioms act_snoc
#print axioms snoc_act
end HigherReconstruction.PCTensor.Words
