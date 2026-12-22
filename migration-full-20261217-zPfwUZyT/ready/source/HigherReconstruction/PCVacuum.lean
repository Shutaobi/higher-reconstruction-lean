import HigherReconstruction.PCSnoc

/-!
# Simultaneous right vacuum in every word degree

Use the product of all word spaces as a test representation only.
This does NOT take a product over degrees in the algebra. The factors
of its right action are ordinary algebraic tensors over k.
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

theorem act_add (a b : Λ) (n : ℕ) (z : W n) :
    act R X (a+b) n z = act R X a n z + act R X b n z := by
  cases n with
  | zero => exact mul_add (show Λ from z) a b
  | succ q =>
    change B q at z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero,zero_add]
    | add _ _ ha hb => simp only [map_add,ha,hb]; exact add_add_add_comm _ _ _ _
    | tmul x y =>
      have he : terminal R X (a+b) y = terminal R X a y + terminal R X b y :=
        Subtype.ext (mul_add y.val a b)
      rw [act_end,act_end,act_end,he,TensorProduct.tmul_add]

theorem act_smul (c : k) (a : Λ) (n : ℕ) (z : W n) :
    act R X (c • a) n z = c • act R X a n z := by
  cases n with
  | zero => exact mul_smul_comm c (show Λ from z) a
  | succ q =>
    change B q at z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero,smul_zero]
    | add _ _ ha hb => simp only [map_add,ha,hb,smul_add]
    | tmul x y =>
      have he : terminal R X (c • a) y = c • terminal R X a y :=
        Subtype.ext (mul_smul_comm c y.val a)
      rw [act_end,act_end,he,TensorProduct.tmul_smul]

theorem act_one (n : ℕ) (z : W n) : act R X 1 n z = z := by
  cases n with
  | zero => exact mul_one (show Λ from z)
  | succ q =>
    change B q at z
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul x y =>
      have he : terminal R X 1 y = y := Subtype.ext (mul_one y.val)
      rw [act_end,he]

theorem act_mul (a b : Λ) (n : ℕ) (z : W n) :
    act R X (a*b) n z = act R X b n (act R X a n z) := by
  cases n with
  | zero => exact (mul_assoc (show Λ from z) a b).symm
  | succ q =>
    change B q at z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul x y =>
      have he : terminal R X (a*b) y = terminal R X b (terminal R X a y) :=
        Subtype.ext (mul_assoc y.val a b).symm
      rw [act_end,act_end,act_end,he]

abbrev State := ∀ n, W n
local notation "S" => State R X

def operator (a : Λ) : Module.End k S where
  toFun z n := act R X a n (z n)
  map_add' z w := funext fun n => map_add (act R X a n) (z n) (w n)
  map_smul' c z := funext fun n => map_smul (act R X a n) c (z n)

def operatorLin : Λ →ₗ[k] (Module.End k S)ᵐᵒᵖ where
  toFun a := MulOpposite.op (operator R X a)
  map_add' a b := by
    apply MulOpposite.unop_injective
    apply LinearMap.ext; intro z
    exact funext fun n => act_add R X a b n (z n)
  map_smul' c a := by
    apply MulOpposite.unop_injective
    apply LinearMap.ext; intro z
    exact funext fun n => act_smul R X c a n (z n)

def coeffAction : Λ →ₐ[k] (Module.End k S)ᵐᵒᵖ :=
  AlgHom.ofLinearMap (operatorLin R X)
    (by
      apply MulOpposite.unop_injective
      apply LinearMap.ext; intro z
      exact funext fun n => act_one R X n (z n))
    (by
      intro a b
      apply MulOpposite.unop_injective
      apply LinearMap.ext; intro z
      exact funext fun n => act_mul R X a b n (z n))

variable (hc : Function.Bijective (scalar R X))

def shift : Module.End k S where
  toFun z := fun
    | 0 => 0
    | q+1 => snoc R X hc q (z q)
  map_add' z w := by
    funext n
    cases n with
    | zero => exact (zero_add _).symm
    | succ q => exact map_add (snoc R X hc q) (z q) (w q)
  map_smul' c z := by
    funext n
    cases n with
    | zero => exact (smul_zero c).symm
    | succ q => exact map_smul (snoc R X hc q) c (z q)

theorem coeff_shift :
    coeffAction R X X.e * MulOpposite.op (shift R X hc) = MulOpposite.op (shift R X hc) := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext; intro z
  funext n
  cases n with
  | zero => rfl
  | succ q => exact snoc_act R X hc q (z q)

theorem shift_coeff :
    MulOpposite.op (shift R X hc) * coeffAction R X X.e = MulOpposite.op (shift R X hc) := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext; intro z
  funext n
  cases n with
  | zero => exact map_zero (act R X X.e 0)
  | succ q => exact act_snoc R X hc q (z q)

def repr : X.Q →ₐ[k] (Module.End k S)ᵐᵒᵖ :=
  X.eval (coeffAction R X) (MulOpposite.op (shift R X hc)) (coeff_shift R X hc) (shift_coeff R X hc)

theorem repr_i (a : Λ) : repr R X hc (X.i a) = coeffAction R X a :=
  X.eval_i _ _ _ _ _

theorem repr_h : repr R X hc X.hc = MulOpposite.op (shift R X hc) :=
  X.eval_hc _ _ _ _

def unitState : S
  | 0 => (1 : Λ)
  | _+1 => 0

def decode (n : ℕ) : X.Q →ₗ[k] W n where
  toFun z := (repr R X hc z).unop (unitState R X) n
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

theorem decode_i (a : Λ) : decode R X hc 0 (X.i a) = a := by
  change (repr R X hc (X.i a)).unop (unitState R X) 0 = _
  rw [repr_i]
  exact one_mul a

theorem decode_act (n : ℕ) (z : X.Q) (a : Λ) :
    decode R X hc n (z * X.i a) = act R X a n (decode R X hc n z) := by
  change (repr R X hc (z * X.i a)).unop (unitState R X) n = _
  rw [map_mul,repr_i]
  rfl

theorem decode_h (n : ℕ) (z : X.Q) :
    decode R X hc (n+1) (z * X.hc) = snoc R X hc n (decode R X hc n z) := by
  change (repr R X hc (z * X.hc)).unop (unitState R X) (n+1) = _
  rw [map_mul,repr_h]
  rfl

#print axioms coeffAction
#print axioms repr
#print axioms decode_i
#print axioms decode_act
#print axioms decode_h
end HigherReconstruction.PCTensor.Words
