import HigherReconstruction.KoszulWick
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.NoncommRing

/-!
# Actual differential on exterior endomorphisms

For the diagonal matrix factorization of Lemma 2.2, the carrier is an
exterior algebra, not a type of formal operator symbols. This file
constructs exterior creation, contraction and the graded commutator
on its actual module endomorphism algebra. It does not identify this
dg algebra with derived Hochschild endomorphisms.
-/

namespace HigherReconstruction.CompletedDiagonalOperators

noncomputable section

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

abbrev Ext (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] := ExteriorAlgebra R V
abbrev Ops (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :=
  Module.End R (Ext R V)

def wedge : V →ₗ[R] Ops R V :=
  (Algebra.lmul R (Ext R V)).toLinearMap.comp (ExteriorAlgebra.ι R)

abbrev contract : Module.Dual R V →ₗ[R] Ops R V :=
  CliffordAlgebra.contractLeft

def scalar (r : R) : Ops R V := algebraMap R (Ops R V) r

@[simp] theorem scalar_apply (r : R) (x : Ext R V) : scalar r x = r • x := by
  rw [scalar, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]

@[simp] theorem wedge_apply (v : V) (x : Ext R V) : wedge v x = ExteriorAlgebra.ι R v * x := rfl

theorem wedge_sq (x : V) : wedge (R := R) x * wedge x = 0 := by
  change Algebra.lmul R (Ext R V) (ExteriorAlgebra.ι R x) *
    Algebra.lmul R (Ext R V) (ExteriorAlgebra.ι R x) = 0
  rw [← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]

theorem contract_sq (a : Module.Dual R V) : contract a * contract a = 0 :=
  LinearMap.ext (CliffordAlgebra.contractLeft_contractLeft a)

theorem wedge_anticommutes (x y : V) :
    wedge (R := R) x * wedge y + wedge y * wedge x = 0 := by
  change Algebra.lmul R (Ext R V) (ExteriorAlgebra.ι R x) *
      Algebra.lmul R (Ext R V) (ExteriorAlgebra.ι R y) +
    Algebra.lmul R (Ext R V) (ExteriorAlgebra.ι R y) *
      Algebra.lmul R (Ext R V) (ExteriorAlgebra.ι R x) = 0
  rw [← map_mul (Algebra.lmul R (Ext R V)), ← map_mul (Algebra.lmul R (Ext R V)),
    ← map_add (Algebra.lmul R (Ext R V)), ExteriorAlgebra.ι_add_mul_swap, map_zero]

theorem contract_anticommutes (a b : Module.Dual R V) :
    contract a * contract b + contract b * contract a = 0 := by
  apply LinearMap.ext
  intro x
  change contract a (contract b x) + contract b (contract a x) = 0
  rw [CliffordAlgebra.contractLeft_comm, neg_add_cancel]

/-- The actual creation-annihilation identity on all exterior forms. -/
theorem basicCAR (a : Module.Dual R V) (v : V) :
    contract a * wedge v + wedge v * contract a = scalar (a v) := by
  apply LinearMap.ext
  intro x
  simp only [Module.End.mul_apply, LinearMap.add_apply, wedge_apply,
    CliffordAlgebra.contractLeft_ι_mul, scalar_apply, sub_add_cancel]

/-- The exterior parity automorphism, viewed as an actual linear map. -/
abbrev grading : Ops R V := (KoszulWick.sign (R := R) (V := V)).toLinearMap

theorem grading_sq : (grading (R := R) (V := V)) * grading = 1 := by
  apply LinearMap.ext
  intro x
  exact CliffordAlgebra.involute_involute x

/-- Parity given by conjugation on the full operator algebra. -/
def parity : Ops R V →ₐ[R] Ops R V where
  toFun t := grading * t * grading
  map_one' := by rw [mul_one, grading_sq]
  map_zero' := by simp
  map_add' x y := by noncomm_ring
  map_mul' x y := by
    have h : grading * x * grading * (grading * y * grading) =
        grading * (x * y) * grading := by
      simp only [mul_assoc]
      rw [← mul_assoc grading grading, grading_sq, one_mul]
    exact h.symm
  commutes' r := by
    rw [← Algebra.commutes r, mul_assoc, grading_sq, mul_one]

theorem parity_twice (t : Ops R V) : parity (parity t) = t := by
  apply LinearMap.ext
  intro x
  change KoszulWick.sign (KoszulWick.sign (t (KoszulWick.sign (KoszulWick.sign x)))) = t x
  rw [CliffordAlgebra.involute_involute, CliffordAlgebra.involute_involute]

theorem parity_wedge (v : V) : parity (wedge (R := R) v) = -wedge v := by
  apply LinearMap.ext
  intro x
  change KoszulWick.sign (ExteriorAlgebra.ι R v * KoszulWick.sign x) =
    -(ExteriorAlgebra.ι R v * x)
  rw [map_mul, CliffordAlgebra.involute_ι, CliffordAlgebra.involute_involute, neg_mul]

theorem parity_contract (a : Module.Dual R V) : parity (contract a) = -contract a := by
  apply LinearMap.ext
  intro x
  change KoszulWick.sign (contract a (KoszulWick.sign x)) = -(contract a x)
  rw [KoszulWick.odd_sign, map_neg, CliffordAlgebra.involute_involute]

/-- d_Δ = ι_a + ε_v, where v includes the Laurent-period factor. -/
def factorization (a : Module.Dual R V) (v : V) : Ops R V :=
  contract a + wedge v

theorem factorization_odd (a : Module.Dual R V) (v : V) :
    parity (factorization a v) = -factorization a v := by
  simp only [factorization, map_add, parity_contract, parity_wedge, neg_add]

theorem factorization_square (a : Module.Dual R V) (v : V) :
    factorization a v * factorization a v = scalar (a v) := by
  unfold factorization
  calc
    _ = contract a * contract a + (contract a * wedge v + wedge v * contract a) +
          wedge v * wedge v := by noncomm_ring
    _ = _ := by rw [contract_sq, basicCAR, wedge_sq, zero_add, add_zero]

/-- The parity-graded commutator acting on actual linear endomorphisms. -/
def delta (D : Ops R V) : Ops R V →ₗ[R] Ops R V :=
  LinearMap.mulLeft R D - (LinearMap.mulRight R D).comp parity.toLinearMap

@[simp] theorem delta_apply (D t : Ops R V) : delta D t = D * t - parity t * D := rfl

theorem delta_square_of_scalar (D t : Ops R V) (r : R)
    (odd : parity D = -D) (sq : D * D = scalar r) :
    delta D (delta D t) = 0 := by
  simp only [delta_apply, map_sub, map_mul, odd, parity_twice]
  calc
    _ = D * D * t - t * (D * D) := by
      apply LinearMap.ext
      intro x
      simp only [Module.End.mul_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, map_neg]
      abel
    _ = 0 := by rw [sq, scalar, Algebra.commutes, sub_self]

theorem delta_sq (a : Module.Dual R V) (v : V) (t : Ops R V) :
    delta (factorization a v) (delta (factorization a v) t) = 0 :=
  delta_square_of_scalar _ _ _ (factorization_odd a v) (factorization_square a v)

theorem delta_mul (D x y : Ops R V) :
    delta D (x * y) = delta D x * y + parity x * delta D y := by
  simp only [delta_apply, map_mul, mul_sub, sub_mul, mul_assoc]
  abel

theorem delta_scalar (D : Ops R V) (r : R) : delta D (scalar r) = 0 := by
  rw [delta_apply, scalar, AlgHom.commutes, Algebra.commutes, sub_self]

theorem delta_wedge (a : Module.Dual R V) (v x : V) :
    delta (factorization a v) (wedge x) = scalar (a x) := by
  rw [delta_apply, parity_wedge,
    show (-wedge x : Ops R V) * factorization a v =
      -(wedge x * factorization a v) from LinearMap.ext (fun _ ↦ rfl),
    sub_neg_eq_add, factorization]
  calc
    _ = (contract a * wedge x + wedge x * contract a) +
          (wedge v * wedge x + wedge x * wedge v) := by noncomm_ring
    _ = _ := by rw [basicCAR, wedge_anticommutes, add_zero]

theorem delta_contract (a b : Module.Dual R V) (v : V) :
    delta (factorization a v) (contract b) = scalar (b v) := by
  rw [delta_apply, parity_contract,
    show (-contract b : Ops R V) * factorization a v =
      -(contract b * factorization a v) from LinearMap.ext (fun _ ↦ rfl),
    sub_neg_eq_add, factorization]
  calc
    _ = (contract a * contract b + contract b * contract a) +
          (contract b * wedge v + wedge v * contract b) := by noncomm_ring
    _ = _ := by rw [contract_anticommutes, basicCAR, zero_add]

#print axioms basicCAR
#print axioms factorization_square
#print axioms delta_sq
#print axioms delta_mul
#print axioms delta_wedge
#print axioms delta_contract

end

end HigherReconstruction.CompletedDiagonalOperators
