import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Tactic.Abel

/-!
# The product comparison in Lemma 2.2

The exterior symbol of a Clifford product need not equal the exterior
product on cochains. We derive a finite ordered contraction formula
from the *defined* Clifford change-of-form map. Then we contract each
nontrivial correction on cycles when the right-hand rows are null there.
No characteristic-zero division or topology occurs in this calculation.
-/

namespace HigherReconstruction.KoszulWick

abbrev E (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] := ExteriorAlgebra R V
abbrev DualPair (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :=
  Module.Dual R V × Module.Dual R V

noncomputable section

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

abbrev c (a : Module.Dual R V) : Module.End R (E R V) :=
  CliffordAlgebra.contractLeft a

abbrev sign : E R V →ₐ[R] E R V := CliffordAlgebra.involute

def signed (a : Module.Dual R V) : Module.End R (E R V) :=
  (c a).comp sign.toLinearMap

theorem odd_sign (a : Module.Dual R V) (x : E R V) :
    c a (sign x) = -(sign (c a x)) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [c, AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero, neg_zero]
  | add x y hx hy =>
    simp only [map_add, hx, hy, neg_add]
  | ι_mul x v hx =>
    simp only [map_mul, CliffordAlgebra.involute_ι, neg_mul, map_neg,
      c, CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, hx, mul_neg]

theorem signed_sign (a : Module.Dual R V) (x : E R V) :
    sign (signed a x) = -(signed a (sign x)) := by
  change sign (c a (sign x)) = -(c a (sign (sign x)))
  rw [CliffordAlgebra.involute_involute, odd_sign, map_neg,
    CliffordAlgebra.involute_involute]

theorem c_signed (a p : Module.Dual R V) (x : E R V) :
    c a (signed p x) = signed p (c a x) := by
  change c a (c p (sign x)) = c p (sign (c a x))
  rw [CliffordAlgebra.contractLeft_comm, odd_sign, map_neg, neg_neg]

theorem signed_wedge (a : Module.Dual R V) (v : V) (x : E R V) :
    signed a (ExteriorAlgebra.ι R v * x) =
      ExteriorAlgebra.ι R v * signed a x - a v • sign x := by
  change c a (sign (ExteriorAlgebra.ι R v * x)) = _
  simp only [map_mul, CliffordAlgebra.involute_ι, neg_mul, map_neg, c,
    CliffordAlgebra.contractLeft_ι_mul, signed, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [neg_sub]

theorem c_mul (a : Module.Dual R V) (x y : E R V) :
    c a (x * y) = c a x * y + sign x * c a y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [c, CliffordAlgebra.contractLeft_algebraMap_mul,
      CliffordAlgebra.contractLeft_algebraMap, zero_mul, zero_add, AlgHom.commutes]
  | add x z hx hz =>
    simp only [add_mul, map_add, hx, hz]; abel
  | ι_mul x v hx =>
    simp only [mul_assoc (CliffordAlgebra.ι _ v), c, CliffordAlgebra.contractLeft_ι_mul,
      hx, map_mul, CliffordAlgebra.involute_ι, sub_mul, smul_mul_assoc,
      mul_add, neg_mul]
    abel

/-- Ordered product of (1 − signedᵢ ⊗ βᵢ) followed by wedge
multiplication, encoded as a bilinear map without forming a tensor
quotient. The ordering will disappear on comparison with Clifford. -/
def mix : List (DualPair R V) → E R V →ₗ[R] E R V →ₗ[R] E R V
  | [] => (Algebra.lmul R (E R V)).toLinearMap
  | (a, b) :: L =>
    let f := mix L
    f - ((f.compl₂ (c b)).flip.compl₂ (signed a)).flip

@[simp] theorem mix_nil (x y : E R V) : mix [] x y = x * y := rfl

@[simp] theorem mix_cons (a b : Module.Dual R V) (L : List (DualPair R V)) (x y : E R V) :
    mix ((a, b) :: L) x y = mix L x y - mix L (signed a x) (c b y) := rfl

theorem mix_left_sub (L : List (DualPair R V)) (x x' y : E R V) :
    mix L (x - x') y = mix L x y - mix L x' y := by
  rw [map_sub, LinearMap.sub_apply]

theorem mix_left_add (L : List (DualPair R V)) (x x' y : E R V) :
    mix L (x + x') y = mix L x y + mix L x' y := by
  rw [map_add, LinearMap.add_apply]

theorem mix_left_smul (L : List (DualPair R V)) (r : R) (x y : E R V) :
    mix L (r • x) y = r • mix L x y := by
  rw [map_smul, LinearMap.smul_apply]

theorem mix_left_neg (L : List (DualPair R V)) (x y : E R V) :
    mix L (-x) y = -mix L x y := by
  rw [map_neg, LinearMap.neg_apply]

theorem mix_scalar (L : List (DualPair R V)) (r : R) (y : E R V) :
    mix L (algebraMap R (E R V) r) y = algebraMap R (E R V) r * y := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    simp only [mix_cons, ih, signed, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.commutes, c, CliffordAlgebra.contractLeft_algebraMap, map_zero,
      LinearMap.zero_apply, sub_zero]

/-- The signed Leibniz rule persists under the entire deformation. -/
theorem mix_contract (L : List (DualPair R V)) (d : Module.Dual R V) (x y : E R V) :
    c d (mix L x y) = mix L (c d x) y + mix L (sign x) (c d y) := by
  induction L generalizing x y with
  | nil => simp only [mix_nil, c_mul]
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    simp only [mix_cons, map_sub, ih, c_signed, signed_sign,
      CliffordAlgebra.contractLeft_comm d b, map_neg, LinearMap.neg_apply, neg_neg, c]
    abel

def rows (v : V) : List (DualPair R V) → Module.Dual R V
  | [] => 0
  | (a, b) :: L => a v • b + rows v L

/-- Recursion for the exterior creation operator. It is the key extra
identity needed to identify the whole ordered formula with Clifford
multiplication, not just its single-contraction terms. -/
theorem mix_wedge (L : List (DualPair R V)) (v : V) (x y : E R V) :
    mix L (ExteriorAlgebra.ι R v * x) y =
      ExteriorAlgebra.ι R v * mix L x y + mix L (sign x) (c (rows v L) y) := by
  induction L generalizing x y with
  | nil => simp [rows, c, mul_assoc]
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    simp only [mix_cons, signed_wedge, mix_left_sub, ih,
      mul_sub, signed_sign, rows, c, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, CliffordAlgebra.contractLeft_contractLeft,
      CliffordAlgebra.contractLeft_comm (rows v L) b,
      map_neg, LinearMap.neg_apply, neg_neg, map_zero]
    abel

abbrev Clif (B : LinearMap.BilinForm R V) := CliffordAlgebra B.toQuadraticMap

theorem form_change (B : LinearMap.BilinForm R V) :
    (-B).toQuadraticMap = (0 : QuadraticForm R V) - B.toQuadraticMap := by simp

def symbol (B : LinearMap.BilinForm R V) : Clif B ≃ₗ[R] E R V :=
  CliffordAlgebra.changeFormEquiv (form_change B)

theorem symbol_wedge (B : LinearMap.BilinForm R V) (v : V) (x : Clif B) :
    symbol B (CliffordAlgebra.ι _ v * x) =
      ExteriorAlgebra.ι R v * symbol B x + c (B v) (symbol B x) := by
  simp [symbol, CliffordAlgebra.changeForm_ι_mul, c]

theorem symbol_contract (B : LinearMap.BilinForm R V) (d : Module.Dual R V) (x : Clif B) :
    symbol B (CliffordAlgebra.contractLeft d x) = c d (symbol B x) :=
  CliffordAlgebra.changeForm_contractLeft (form_change B) d x

/-- Every correction term is accounted for by an actual formula for
the product of any elements. We permit an arbitrary row decomposition. -/
theorem product_symbol (B : LinearMap.BilinForm R V) (L : List (DualPair R V))
    (decompose : ∀ v, rows v L = B v) (x y : Clif B) :
    symbol B (x * y) = mix L (symbol B x) (symbol B y) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [show symbol B (algebraMap R (Clif B) r) = algebraMap R (E R V) r from
      CliffordAlgebra.changeForm_algebraMap (form_change B) r, mix_scalar]
    simp only [← Algebra.smul_def, map_smul]
  | add x z hx hz => simp only [add_mul, map_add, hx, hz, LinearMap.add_apply]
  | ι_mul x v hx =>
    rw [mul_assoc, symbol_wedge, hx, symbol_wedge, mix_left_add, mix_wedge,
      decompose, mix_contract]
    abel

theorem mix_boundary_right (d : Module.Dual R V) (L : List (DualPair R V)) {x : E R V}
    (hx : c d x = 0) (y : E R V) :
    mix L x (c d y) = c d (mix L (sign x) y) := by
  rw [mix_contract, CliffordAlgebra.involute_involute, odd_sign, hx, map_zero, neg_zero,
    map_zero, LinearMap.zero_apply, zero_add]

/-- With the Hessian rows null on cycles, the entire difference is a
boundary, including terms with two or more contractions. -/
theorem mix_diff_boundary (d : Module.Dual R V) (L : List (DualPair R V))
    (vanish : ∀ p ∈ L, ∀ v : E R V, c d v = 0 → ∃ b, c d b = c p.2 v)
    (x y : E R V) (hx : c d x = 0) (hy : c d y = 0) :
    ∃ b, c d b = mix L x y - x * y := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨q, hq⟩ := ih fun i hi ↦ vanish i (List.mem_cons_of_mem _ hi)
    obtain ⟨r, hr⟩ := vanish (a, b) List.mem_cons_self y hy
    have hz : c d (signed a x) = 0 := by rw [c_signed, hx, map_zero]
    refine ⟨q - mix L (sign (signed a x)) r, ?_⟩
    rw [map_sub, hq, ← mix_boundary_right d L hz, hr, mix_cons, sub_right_comm]

theorem product_boundary (d : Module.Dual R V) (B : LinearMap.BilinForm R V)
    (L : List (DualPair R V)) (decompose : ∀ v, rows v L = B v)
    (vanish : ∀ p ∈ L, ∀ v : E R V, c d v = 0 → ∃ b, c d b = c p.2 v)
    (x y : Clif B)
    (hx : CliffordAlgebra.contractLeft d x = 0)
    (hy : CliffordAlgebra.contractLeft d y = 0) :
    ∃ b, c d b = symbol B (x * y) - symbol B x * symbol B y := by
  rw [product_symbol B L decompose]
  exact mix_diff_boundary d L vanish _ _
    (by rw [← symbol_contract, hx, map_zero])
    (by rw [← symbol_contract, hy, map_zero])

#print axioms mix_wedge
#print axioms product_symbol
#print axioms product_boundary

end

end HigherReconstruction.KoszulWick
