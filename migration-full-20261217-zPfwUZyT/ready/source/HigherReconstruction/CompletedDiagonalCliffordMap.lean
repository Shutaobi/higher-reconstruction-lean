import HigherReconstruction.CompletedDiagonalOperators

/-!
# A genuine map from the mixed Clifford model to End(Δ)

The map is supplied by the universal property using actual creation
and corrected contractions. This file proves that it intertwines
the differentials. Bijectivity / the normal-form basis is a separate
problem, not a premise of the comparison.
-/

namespace HigherReconstruction.CompletedDiagonalCliffordMap

open CompletedDiagonalOperators

noncomputable section

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

abbrev Pair (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :=
  V × Module.Dual R V

abbrev first : Pair R V →ₗ[R] V := LinearMap.fst R V (Module.Dual R V)
abbrev second : Pair R V →ₗ[R] Module.Dual R V := LinearMap.snd R V (Module.Dual R V)

variable (u : R) (H : Module.Dual R V →ₗ[R] V)

/-- (v,f) acts by ε_(v−uHf) + ι_f. -/
def shifted : Pair R V →ₗ[R] V := first - u • H.comp second

theorem shifted_apply (x : Pair R V) : shifted u H x = x.1 - u • H x.2 := rfl

def mixedBilin : LinearMap.BilinForm R (Pair R V) :=
  LinearMap.mk₂ R (fun x y ↦ x.2 (shifted u H y))
    (fun x y z ↦ by simp only [Prod.snd_add, LinearMap.add_apply])
    (fun r x z ↦ by simp only [Prod.smul_snd, LinearMap.smul_apply])
    (fun x y z ↦ by
      change x.2 (shifted u H (y + z)) = x.2 (shifted u H y) + x.2 (shifted u H z)
      rw [map_add, map_add])
    (fun r x y ↦ by
      change x.2 (shifted u H (r • y)) = r • x.2 (shifted u H y)
      rw [map_smul, map_smul])

def generator : Pair R V →ₗ[R] Ops R V := wedge.comp (shifted u H) + contract.comp second

theorem generator_apply (x : Pair R V) :
    generator u H x = wedge (shifted u H x) + contract x.2 := rfl

theorem generator_square (x : Pair R V) :
    generator u H x * generator u H x = scalar ((mixedBilin u H).toQuadraticMap x) := by
  rw [generator_apply, add_comm (wedge _), ← factorization]
  exact factorization_square x.2 (shifted u H x)

abbrev Mixed := CliffordAlgebra (mixedBilin u H).toQuadraticMap

/-- The actual representation, not an assumed map of products. -/
def represent : Mixed u H →ₐ[R] Ops R V :=
  (CliffordAlgebra.lift (mixedBilin u H).toQuadraticMap) ⟨generator u H, generator_square u H⟩

@[simp] theorem represent_ι (x : Pair R V) :
    represent u H (CliffordAlgebra.ι (mixedBilin u H).toQuadraticMap x) = generator u H x :=
  CliffordAlgebra.lift_ι_apply (generator u H) (generator_square u H) x

theorem generator_odd (x : Pair R V) :
    parity (generator u H x) = -(generator u H x) := by
  simp only [generator_apply, map_add, parity_wedge, parity_contract, neg_add]

theorem represent_parity (x : Mixed u H) :
    parity (represent u H x) = represent u H (CliffordAlgebra.involute x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp only [AlgHom.commutes]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    simp only [map_mul, represent_ι, generator_odd, CliffordAlgebra.involute_ι, map_neg, hx]

/-- Values of d on the generators in the new coordinates. -/
def weight (a : Module.Dual R V) (v : V) : Module.Dual R (Pair R V) :=
  a.comp (shifted u H) + (LinearMap.applyₗ (R := R) (M₂ := R) v).comp second

theorem weight_apply (a : Module.Dual R V) (v : V) (x : Pair R V) :
    weight u H a v x = a (shifted u H x) + x.2 v := rfl

theorem delta_generator (a : Module.Dual R V) (v : V) (x : Pair R V) :
    delta (factorization a v) (generator u H x) = scalar (weight u H a v x) := by
  simp only [generator_apply, map_add, delta_wedge, delta_contract, weight_apply, scalar]

/-- Chain identity from mixed Clifford contraction to the actual
graded commutator. Uses no normal-form, rank, or quasi-isomorphism
assumption. -/
theorem represent_chain (a : Module.Dual R V) (v : V) (x : Mixed u H) :
    delta (factorization a v) (represent u H x) =
      represent u H (CliffordAlgebra.contractLeft (weight u H a v) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero]
    exact delta_scalar _ r
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x m hx =>
    have nn (s t : Ops R V) : (-s) * t = -(s * t) :=
      LinearMap.ext (fun _ ↦ rfl)
    simp only [map_mul, delta_mul, represent_ι, delta_generator, generator_odd, hx,
      CliffordAlgebra.contractLeft_ι_mul, scalar, nn,
      Algebra.smul_def, sub_eq_add_neg, map_add, map_neg, AlgHom.commutes]

def corrected (f : Module.Dual R V) : Ops R V :=
  contract f - u • wedge (R := R) (H f)

theorem corrected_as_generator (f : Module.Dual R V) :
    corrected u H f = generator u H (0, f) := by
  rw [generator_apply, shifted_apply]
  change contract f - u • wedge (R := R) (H f) = wedge (0 - u • H f) + contract f
  rw [zero_sub, map_neg, map_smul, add_comm, ← sub_eq_add_neg]

theorem delta_corrected (a : Module.Dual R V) (v : V) (f : Module.Dual R V) :
    delta (factorization a v) (corrected u H f) = scalar (f v - u * a (H f)) := by
  rw [corrected_as_generator, delta_generator, weight_apply, shifted_apply]
  simp only [zero_sub, map_neg, map_smul, smul_eq_mul]
  rw [add_comm, ← sub_eq_add_neg]

theorem correctedCAR (f g : Module.Dual R V) :
    corrected u H f * corrected u H g + corrected u H g * corrected u H f =
      scalar (-u * (f (H g) + g (H f))) := by
  let p : Pair R V := (0, f)
  let q : Pair R V := (0, g)
  have eq := congrArg (represent u H)
    (CliffordAlgebra.ι_mul_ι_add_swap (Q := (mixedBilin u H).toQuadraticMap) p q)
  simp only [map_add, map_mul, represent_ι, AlgHom.commutes,
    LinearMap.BilinMap.polar_toQuadraticMap] at eq
  rw [corrected_as_generator, corrected_as_generator]
  change generator u H p * generator u H q + generator u H q * generator u H p = _
  rw [eq, scalar, ← map_add]
  apply congrArg (algebraMap R (Ops R V))
  change f (shifted u H (0, g)) + g (shifted u H (0, f)) = _
  simp only [shifted_apply, zero_sub, map_neg, map_smul, smul_eq_mul]
  rw [neg_mul, mul_add, neg_add]

#print axioms generator_square
#print axioms represent_chain
#print axioms delta_corrected
#print axioms correctedCAR

end

end HigherReconstruction.CompletedDiagonalCliffordMap
