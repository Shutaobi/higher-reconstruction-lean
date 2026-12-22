import HigherReconstruction.CompletedDiagonalOperators

/-!
# Splitting off one exterior coordinate on the actual carrier

For a free additional axis e and its dual f, write
  x = i(p x) + e · i(p (ι_f x)).
The coefficients and the uniqueness are computed for every exterior
form, using the exterior-algebra induction principle. In particular
one does not assume a monomial basis or an abstract Clifford rank.
-/

namespace HigherReconstruction.ExteriorSplit

open CompletedDiagonalOperators

noncomputable section

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

abbrev Old (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] := Ext R V
abbrev New (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] := Ext R (V × R)

def axis : V × R := (0, 1)
def axisDual : Module.Dual R (V × R) := LinearMap.snd R V R

def embed : Old R V →ₐ[R] New R V :=
  ExteriorAlgebra.map (LinearMap.inl R V R)

def project : New R V →ₐ[R] Old R V :=
  ExteriorAlgebra.map (LinearMap.fst R V R)

def eps : New R V := ExteriorAlgebra.ι R (axis (R := R) (V := V))

@[simp] theorem eps_sq : (eps (R := R) (V := V)) * eps = 0 :=
  ExteriorAlgebra.ι_sq_zero _

@[simp] theorem embed_creation (v : V) :
    embed (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R (v, (0 : R)) :=
  ExteriorAlgebra.map_apply_ι _ _

@[simp] theorem project_creation (v : V × R) :
    project (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R v.1 :=
  ExteriorAlgebra.map_apply_ι _ _

@[simp] theorem project_eps : project (eps (R := R) (V := V)) = 0 := by
  simp only [eps, project_creation, axis, map_zero]

theorem project_embed_hom :
    (project (R := R) (V := V)).comp embed = AlgHom.id R (Old R V) := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    embed_creation, project_creation, AlgHom.id_apply]

@[simp] theorem project_embed (x : Old R V) : project (embed x) = x :=
  congrArg (fun f : Old R V →ₐ[R] Old R V ↦ f x) project_embed_hom

theorem contract_embed (f : Module.Dual R V) (x : Old R V) :
    contract (f.comp (LinearMap.fst R V R)) (embed x) = embed (contract f x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    change contract (f.comp (LinearMap.fst R V R)) (embed (ExteriorAlgebra.ι R v * x)) =
      embed (contract f (ExteriorAlgebra.ι R v * x))
    simp only [map_mul, embed_creation, CliffordAlgebra.contractLeft_ι_mul, hx,
      LinearMap.comp_apply, LinearMap.fst_apply, map_sub, map_smul]

@[simp] theorem axis_contract_embed (x : Old R V) :
    contract axisDual (embed x) = 0 := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp only [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | ι_mul x v hx =>
    change contract axisDual (embed (ExteriorAlgebra.ι R v * x)) = 0
    rw [map_mul, embed_creation, CliffordAlgebra.contractLeft_ι_mul]
    rw [show axisDual (R := R) (v, (0 : R)) = 0 from rfl, zero_smul, hx, mul_zero, sub_zero]

theorem axis_contract_eps (x : New R V) :
    contract axisDual (eps * x) = x - eps * contract axisDual x := by
  simp only [eps, CliffordAlgebra.contractLeft_ι_mul, axisDual,
    LinearMap.snd_apply, axis, one_smul]

theorem inclusion_axis_comm (v : V) :
    eps (R := R) * ExteriorAlgebra.ι R (v, (0 : R)) =
      -(ExteriorAlgebra.ι R (v, (0 : R)) * eps) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

theorem creation_split (v : V × R) :
    ExteriorAlgebra.ι R v = ExteriorAlgebra.ι R (v.1, (0 : R)) + v.2 • eps := by
  have h : v = (v.1, 0) + v.2 • (axis (R := R) (V := V)) := by
    apply Prod.ext <;> simp [axis]
  conv_lhs => rw [h]
  rw [map_add, map_smul, eps]

theorem exterior_expansion (x : New R V) :
    embed (project x) + eps * embed (project (contract axisDual x)) = x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
      map_zero, mul_zero, add_zero]
  | add x y hx hy =>
    simp only [map_add, mul_add]
    conv_rhs => rw [← hx, ← hy]
    abel
  | ι_mul x v hx =>
    change embed (project (ExteriorAlgebra.ι R v * x)) +
      eps * embed (project (contract axisDual (ExteriorAlgebra.ι R v * x))) =
      ExteriorAlgebra.ι R v * x
    simp only [map_mul, project_creation, embed_creation, CliffordAlgebra.contractLeft_ι_mul,
      axisDual, LinearMap.snd_apply, map_sub, map_smul]
    conv_rhs => rw [← hx, creation_split v]
    simp only [axisDual, contract, mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      inclusion_axis_comm, eps_sq, zero_mul, smul_zero, neg_mul]
    abel

def decompose : New R V →ₗ[R] Old R V × Old R V :=
  project.toLinearMap.prod (project.toLinearMap.comp (contract axisDual))

def assemble : Old R V × Old R V →ₗ[R] New R V :=
  embed.toLinearMap.comp (LinearMap.fst R (Old R V) (Old R V)) +
    (LinearMap.mulLeft R eps).comp (embed.toLinearMap.comp (LinearMap.snd R (Old R V) (Old R V)))

theorem assemble_apply (x y : Old R V) :
    assemble (x, y) = embed x + eps * embed y := rfl

theorem decompose_apply (x : New R V) :
    decompose x = (project x, project (contract axisDual x)) := rfl

theorem decompose_assemble (x y : Old R V) :
    decompose (assemble (x, y)) = (x, y) := by
  rw [assemble_apply, decompose_apply]
  apply Prod.ext
  · simp
  · change project (contract axisDual (embed x + eps * embed y)) = y
    simp only [map_add, axis_contract_embed, axis_contract_eps, project_embed, mul_zero,
      sub_zero, zero_add]

/-- An explicit, computable-in-the-coordinates doubling equivalence. -/
def equiv : New R V ≃ₗ[R] Old R V × Old R V :=
  LinearEquiv.ofLinear decompose assemble
    (LinearMap.ext (fun ⟨x, y⟩ ↦ decompose_assemble x y))
    (LinearMap.ext (fun x ↦ exterior_expansion x))

/-- Creation on the additional axis is the lower-left matrix unit. -/
theorem assemble_axis (x y : Old R V) :
    wedge (axis (R := R) (V := V)) (assemble (x, y)) = assemble (0, x) := by
  rw [assemble_apply, assemble_apply]
  change eps * (embed x + eps * embed y) = embed 0 + eps * embed x
  rw [mul_add, ← mul_assoc, eps_sq, zero_mul, add_zero, map_zero, zero_add]

/-- Contraction on the additional axis is the upper-right matrix unit. -/
theorem assemble_axisDual (x y : Old R V) :
    contract axisDual (assemble (x, y)) = assemble (y, 0) := by
  simp only [assemble_apply, map_add, axis_contract_embed, axis_contract_eps,
    map_zero, mul_zero, sub_zero, zero_add, add_zero]

/-- An old creation acts with opposite signs on the two blocks. -/
theorem assemble_old_wedge (v : V) (x y : Old R V) :
    wedge (v, (0 : R)) (assemble (x, y)) = assemble (wedge v x, -(wedge v y)) := by
  have h : ExteriorAlgebra.ι R (v, (0 : R)) * eps =
      -(eps * ExteriorAlgebra.ι R (v, (0 : R))) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  simp only [assemble_apply, wedge_apply, map_mul, embed_creation, map_neg,
    mul_add, ← mul_assoc, h, mul_neg, neg_mul]

/-- An old contraction acts with the same block sign rule. -/
theorem assemble_old_contract (f : Module.Dual R V) (x y : Old R V) :
    contract (f.comp (LinearMap.fst R V R)) (assemble (x, y)) =
      assemble (contract f x, -(contract f y)) := by
  simp only [assemble_apply, map_add, contract_embed, map_neg]
  have eq : (f.comp (LinearMap.fst R V R)) (axis (R := R) (V := V)) = 0 := map_zero f
  rw [eps, CliffordAlgebra.contractLeft_ι_mul, eq, zero_smul, zero_sub,
    ← eps, contract_embed, mul_neg]

#print axioms exterior_expansion
#print axioms equiv
#print axioms assemble_axis
#print axioms assemble_axisDual
#print axioms assemble_old_wedge
#print axioms assemble_old_contract

end

end HigherReconstruction.ExteriorSplit
