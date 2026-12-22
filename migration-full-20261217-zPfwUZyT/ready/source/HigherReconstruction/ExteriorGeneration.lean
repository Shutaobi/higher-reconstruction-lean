import HigherReconstruction.ExteriorSplit
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Creating all four operator blocks by the extra exterior direction

Adding a free coordinate doubles the exterior carrier. This file
derives, rather than assumes, that generation by creation and
contraction ascends through this doubling. The true mixed Clifford
chain map then contains these generators in its range.
-/

namespace HigherReconstruction.ExteriorGeneration

open CompletedDiagonalOperators ExteriorSplit

set_option maxHeartbeats 300000

noncomputable section

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def generated (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :
    Subalgebra R (Ops R V) :=
  Algebra.adjoin R (Set.range wedge ∪ Set.range contract)

theorem wedge_mem (v : V) : wedge v ∈ generated R V :=
  Algebra.subset_adjoin (Or.inl ⟨v, rfl⟩)

theorem contract_mem (f : Module.Dual R V) : contract f ∈ generated R V :=
  Algebra.subset_adjoin (Or.inr ⟨f, rfl⟩)

abbrev down : Ops R (V × R) := wedge (axis (R := R) (V := V))
abbrev up : Ops R (V × R) := contract (axisDual (R := R) (V := V))

def corner (f : Ops R V) : Ops R (V × R) :=
  assemble.comp
    ((LinearMap.inl R (Old R V) (Old R V)).comp
      (f.comp ((LinearMap.fst R (Old R V) (Old R V)).comp decompose)))

theorem corner_on (f : Ops R V) (x y : Old R V) :
    corner f (assemble (x, y)) = assemble (f x, 0) := by
  simp only [corner, LinearMap.comp_apply, decompose_assemble,
    LinearMap.fst_apply, LinearMap.inl_apply]

theorem ops_ext {f g : Ops R (V × R)}
    (h : ∀ x y : Old R V, f (assemble (x, y)) = g (assemble (x, y))) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, b, hh⟩ : ∃ a b : Old R V, assemble (a, b) = x := by
    exact ⟨(decompose x).1, (decompose x).2, exterior_expansion x⟩
  rw [← hh]
  exact h a b

theorem corner_zero : corner (0 : Ops R V) = 0 := by
  apply ops_ext
  intro x y
  simp only [corner_on, LinearMap.zero_apply, ← Prod.zero_eq_mk, map_zero]

theorem corner_add (f g : Ops R V) : corner (f + g) = corner f + corner g := by
  apply ops_ext
  intro x y
  change corner (f + g) (assemble (x, y)) = corner f (assemble (x, y)) +
    corner g (assemble (x, y))
  rw [corner_on, corner_on, corner_on, ← map_add]
  congr 1
  exact Prod.ext rfl (zero_add 0).symm

theorem corner_mul (f g : Ops R V) : corner (f * g) = corner f * corner g := by
  apply ops_ext
  intro x y
  simp only [Module.End.mul_apply, corner_on]

theorem corner_one : corner (1 : Ops R V) = up * down := by
  apply ops_ext
  intro x y
  simp only [Module.End.mul_apply, corner_on, Module.End.one_apply, assemble_axis,
    assemble_axisDual]

theorem corner_scalar (r : R) :
    corner (scalar r : Ops R V) = r • ((up * down) : Ops R (V × R)) := by
  apply ops_ext
  intro x y
  change corner (scalar r) (assemble (x, y)) = r • (((up * down) : Ops R (V × R)) (assemble (x, y)))
  simp only [corner_on, scalar_apply, Module.End.mul_apply, assemble_axis, assemble_axisDual,
    ← map_smul]
  rw [Prod.smul_mk, smul_zero]

theorem corner_old_wedge (v : V) :
    corner (wedge v : Ops R V) = up * down * wedge (v, (0 : R)) * (up * down) := by
  apply ops_ext
  intro x y
  simp only [← corner_one, Module.End.mul_apply, corner_on, Module.End.one_apply,
    assemble_old_wedge, map_zero, neg_zero]

theorem corner_old_contract (f : Module.Dual R V) :
    corner (contract f) =
      up * down * contract (f.comp (LinearMap.fst R V R)) * (up * down) := by
  apply ops_ext
  intro x y
  simp only [← corner_one, Module.End.mul_apply, corner_on, Module.End.one_apply,
    assemble_old_contract, map_zero, neg_zero]

def preimageCorner : Subalgebra R (Ops R V) where
  carrier := {f | corner f ∈ generated R (V × R)}
  zero_mem' := by
    change corner (0 : Ops R V) ∈ generated R (V × R)
    rw [corner_zero]
    exact (generated R (V × R)).zero_mem
  one_mem' := by
    change corner (1 : Ops R V) ∈ generated R (V × R)
    rw [corner_one]
    exact (generated R (V × R)).mul_mem (contract_mem _) (wedge_mem _)
  add_mem' {x y} hx hy := by
    change corner (x + y) ∈ generated R (V × R)
    rw [corner_add]
    exact (generated R (V × R)).add_mem hx hy
  mul_mem' {x y} hx hy := by
    change corner (x * y) ∈ generated R (V × R)
    rw [corner_mul]
    exact (generated R (V × R)).mul_mem hx hy
  algebraMap_mem' r := by
    change corner (scalar r : Ops R V) ∈ generated R (V × R)
    rw [corner_scalar]
    exact (generated R (V × R)).smul_mem
      ((generated R (V × R)).mul_mem (contract_mem _) (wedge_mem _)) r

theorem adjoin_le_corner : generated R V ≤ preimageCorner := by
  apply Algebra.adjoin_le
  intro f hf
  rcases hf with ⟨v, rfl⟩ | ⟨q, rfl⟩
  · change corner (wedge v) ∈ generated R (V × R)
    rw [corner_old_wedge]
    exact (generated R (V × R)).mul_mem
      ((generated R (V × R)).mul_mem
        ((generated R (V × R)).mul_mem (contract_mem _) (wedge_mem _)) (wedge_mem _))
      ((generated R (V × R)).mul_mem (contract_mem _) (wedge_mem _))
  · change corner (contract q) ∈ generated R (V × R)
    rw [corner_old_contract]
    exact (generated R (V × R)).mul_mem
      ((generated R (V × R)).mul_mem
        ((generated R (V × R)).mul_mem (contract_mem _) (wedge_mem _)) (contract_mem _))
      ((generated R (V × R)).mul_mem (contract_mem _) (wedge_mem _))

/-- Four actual endomorphisms on the old carrier, obtained from the
blocks of an arbitrary operator on the new carrier. -/
def blockMap (f : Ops R (V × R)) :
    Old R V × Old R V →ₗ[R] Old R V × Old R V :=
  decompose.comp (f.comp assemble)

def b11 (f : Ops R (V × R)) : Ops R V :=
  (LinearMap.fst R (Old R V) (Old R V)).comp
    ((blockMap f).comp (LinearMap.inl R (Old R V) (Old R V)))

def b12 (f : Ops R (V × R)) : Ops R V :=
  (LinearMap.fst R (Old R V) (Old R V)).comp
    ((blockMap f).comp (LinearMap.inr R (Old R V) (Old R V)))

def b21 (f : Ops R (V × R)) : Ops R V :=
  (LinearMap.snd R (Old R V) (Old R V)).comp
    ((blockMap f).comp (LinearMap.inl R (Old R V) (Old R V)))

def b22 (f : Ops R (V × R)) : Ops R V :=
  (LinearMap.snd R (Old R V) (Old R V)).comp
    ((blockMap f).comp (LinearMap.inr R (Old R V) (Old R V)))

theorem blockMap_apply (f : Ops R (V × R)) (x y : Old R V) :
    blockMap f (x, y) = (b11 f x + b12 f y, b21 f x + b22 f y) := by
  have h : (x, y) = ((x, 0) + (0, y) : Old R V × Old R V) := by simp
  conv_lhs => rw [h, map_add]
  rfl

theorem four_blocks (f : Ops R (V × R)) :
    f = corner (b11 f) + corner (b12 f) * up +
      down * corner (b21 f) + down * corner (b22 f) * up := by
  apply ops_ext
  intro x y
  have h := exterior_expansion (f (assemble (x, y)))
  have hh : assemble (blockMap f (x, y)) = f (assemble (x, y)) := h
  conv_lhs => rw [← hh, blockMap_apply]
  simp only [LinearMap.add_apply, Module.End.mul_apply, corner_on,
    assemble_axis, assemble_axisDual]
  rw [← map_add, ← map_add, ← map_add]
  congr 1; simp

theorem generated_step (h : generated R V = ⊤) :
    generated R (V × R) = ⊤ := by
  apply top_unique
  intro f _
  have hl (g : Ops R V) : corner g ∈ generated R (V × R) := by
    have hh : g ∈ generated R V := by rw [h]; trivial
    exact adjoin_le_corner hh
  have hu : up ∈ generated R (V × R) := contract_mem _
  have hd : down ∈ generated R (V × R) := wedge_mem _
  rw [four_blocks f]
  exact (generated R (V × R)).add_mem
    ((generated R (V × R)).add_mem
      ((generated R (V × R)).add_mem (hl _) ((generated R (V × R)).mul_mem (hl _) hu))
      ((generated R (V × R)).mul_mem hd (hl _)))
    ((generated R (V × R)).mul_mem ((generated R (V × R)).mul_mem hd (hl _)) hu)

#print axioms four_blocks
#print axioms generated_step

end

end HigherReconstruction.ExteriorGeneration
