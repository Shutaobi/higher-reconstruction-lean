import HigherReconstruction.ExteriorCoordinates
import Mathlib.RingTheory.Ideal.Operations

/-!
# Pure Koszul augmentation under one exterior-coordinate extension

The actual contraction on the exterior algebra splits into a two-by-two
cone differential, including the negative sign in the second block.
The lifting proof uses the next nonzerodivisor only at the exact quotient
where it is needed. No general Koszul exactness theorem is assumed.
-/

namespace HigherReconstruction.KoszulExteriorCone

open CompletedDiagonalOperators ExteriorSplit ExteriorCoordinates

noncomputable section

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

abbrev aug : Ext R V →ₐ[R] R := ExteriorAlgebra.algebraMapInv

@[simp] theorem aug_ι (v : V) : aug (ExteriorAlgebra.ι R v) = 0 := by
  rw [aug, ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply]
  rfl

@[simp] theorem aug_embed (x : Ext R V) : aug (embed x) = aug x := by
  have h : (aug (R := R) (V := V × R)).comp embed = aug := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change aug (embed (ExteriorAlgebra.ι R v)) = aug (ExteriorAlgebra.ι R v)
    rw [embed_creation, aug_ι, aug_ι]
  exact AlgHom.congr_fun h x

@[simp] theorem aug_assemble (x y : Ext R V) : aug (assemble (x, y)) = aug x := by
  simp only [assemble_apply, map_add, map_mul, aug_embed, eps, aug_ι, zero_mul, add_zero]

def splitWeight (a : Module.Dual R V) (r : R) : Module.Dual R (V × R) :=
  a.comp (LinearMap.fst R V R) + r • axisDual

/-- The exact matrix of contraction with the last coordinate added. -/
theorem split_d (a : Module.Dual R V) (r : R) (x y : Ext R V) :
    contract (splitWeight a r) (assemble (x, y)) =
      assemble (contract a x + r • y, -(contract a y)) := by
  let L : Module.Dual R (V × R) →ₗ[R] Ops R (V × R) := contract
  have h : contract (splitWeight a r) = contract (a.comp (LinearMap.fst R V R)) +
      r • (contract (axisDual (R := R) (V := V)) : Ops R (V × R)) := by
    change L (a.comp (LinearMap.fst R V R) + r • axisDual) =
      L (a.comp (LinearMap.fst R V R)) + r • L axisDual
    rw [map_add, map_smul]
  rw [h]
  change contract (a.comp (LinearMap.fst R V R)) (assemble (x, y)) +
      r • contract (axisDual (R := R) (V := V)) (assemble (x, y)) = _
  rw [assemble_old_contract, assemble_axisDual, ← map_smul, ← map_add]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]


theorem assemble_eq_zero {x y : Ext R V} (h : assemble (x, y) = 0) :
    x = 0 ∧ y = 0 := by
  have hh := congrArg (decompose (R := R) (V := V)) h
  rw [decompose_assemble, map_zero] at hh
  exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩

theorem as_blocks (x : Ext R (V × R)) : ∃ a b : Ext R V, assemble (a, b) = x :=
  ⟨(decompose x).1, (decompose x).2, exterior_expansion x⟩

/-- The exact cycle/boundary criterion for the augmentation modulo A.
The scalar augmentation is already split on the algebraic module. -/
structure ExactIn (a : Module.Dual R V) (A : Ideal R) : Prop where
  boundaries : ∀ x : Ext R V, aug (contract a x) ∈ A
  lift_cycle : ∀ x : Ext R V, contract a x = 0 → aug x ∈ A → ∃ y, contract a y = x

theorem exact_zero_rank [Subsingleton V] (a : Module.Dual R V) :
    ExactIn a (⊥ : Ideal R) := by
  have ha : a = 0 := by
    apply LinearMap.ext
    intro v
    rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]
  refine ⟨?_, ?_⟩
  · intro x
    simp only [ha, map_zero, LinearMap.zero_apply, Submodule.zero_mem]
  · intro x _ hx
    have h : aug x = 0 := (Submodule.mem_bot R).mp hx
    have he : x = aug x • 1 := exterior_eq_smul_one R V x
    rw [h, zero_smul] at he
    exact ⟨0, (map_zero _).trans he.symm⟩

/-- One actual cone step of the Koszul lifting argument. -/
theorem exact_step (a : Module.Dual R V) (r : R) (A : Ideal R) (h : ExactIn a A)
    (reg : ∀ x : R, r * x ∈ A → x ∈ A) :
    ExactIn (splitWeight a r) (A ⊔ Ideal.span {r}) := by
  let J : Ideal R := A ⊔ Ideal.span {r}
  have hr (z : R) : r * z ∈ J :=
    Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self r))
  refine ⟨?_, ?_⟩
  · intro z
    obtain ⟨x, y, rfl⟩ := as_blocks z
    rw [split_d, aug_assemble, map_add, map_smul, smul_eq_mul]
    exact J.add_mem (Submodule.mem_sup_left (h.boundaries x)) (hr _)
  · intro z hz haug
    obtain ⟨x, y, rfl⟩ := as_blocks z
    rw [split_d] at hz
    rw [aug_assemble] at haug
    obtain ⟨hx, hy'⟩ := assemble_eq_zero hz
    have hy : contract a y = 0 := neg_eq_zero.mp hy'
    have hry : r * aug y ∈ A := by
      have hh := congrArg (aug (R := R) (V := V)) hx
      simp only [map_add, map_smul, smul_eq_mul, map_zero] at hh
      rw [eq_neg_of_add_eq_zero_right hh]
      exact A.neg_mem (h.boundaries x)
    obtain ⟨b, hb⟩ := h.lift_cycle y hy (reg _ hry)
    let q := x + r • b
    have hq : contract a q = 0 := by simp only [q, map_add, map_smul, hb, hx]
    have hqa : aug q ∈ J := by
      rw [show q = x + r • b from rfl, map_add, map_smul, smul_eq_mul]
      exact J.add_mem haug (hr _)
    obtain ⟨p, hp, s, hs, hps⟩ := Submodule.mem_sup.mp hqa
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hs
    let v : Ext R V := algebraMap R (Ext R V) t
    have hv : aug v = t := aug.commutes t
    have hdv : contract a v = 0 := CliffordAlgebra.contractLeft_algebraMap (0 : QuadraticForm R V) a t
    have hqv : contract a (q - r • v) = 0 := by
      simp only [map_sub, map_smul, hq, hdv, smul_zero, sub_zero]
    have hqva : aug (q - r • v) ∈ A := by
      rw [map_sub, map_smul, hv, smul_eq_mul, ← ht, ← hps, add_sub_cancel_right]
      exact hp
    obtain ⟨c, hc⟩ := h.lift_cycle (q - r • v) hqv hqva
    refine ⟨assemble (c, v - b), ?_⟩
    rw [split_d]
    apply congrArg assemble
    apply Prod.ext
    · change contract a c + r • (v - b) = x
      rw [hc, smul_sub, show q = x + r • b from rfl]
      abel
    · change -(contract a (v - b)) = y
      rw [map_sub, hdv, hb, zero_sub, neg_neg]

@[simp] theorem aug_congr (e : V ≃ₗ[R] W) (x : Ext R V) :
    aug (exteriorCongr e x) = aug x := by
  have h : (aug (R := R) (V := W)).comp (exteriorCongr e).toAlgHom = aug := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change aug (exteriorCongr e (ExteriorAlgebra.ι R v)) = aug (ExteriorAlgebra.ι R v)
    rw [exteriorCongr_creation, aug_ι, aug_ι]
  exact AlgHom.congr_fun h x

theorem exact_congr (e : V ≃ₗ[R] W) (a : Module.Dual R V) (A : Ideal R) (h : ExactIn a A) :
    ExactIn (a.comp e.symm.toLinearMap) A := by
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := (exteriorCongr e).surjective x
    rw [exteriorCongr_contract, aug_congr]
    exact h.boundaries y
  · intro x hx ha
    obtain ⟨y, rfl⟩ := (exteriorCongr e).surjective x
    rw [exteriorCongr_contract, ← (exteriorCongr e).map_zero] at hx
    rw [aug_congr] at ha
    obtain ⟨z, hz⟩ := h.lift_cycle y ((exteriorCongr e).injective hx) ha
    exact ⟨exteriorCongr e z, (exteriorCongr_contract e a z).trans (congrArg (exteriorCongr e) hz)⟩

#print axioms split_d
#print axioms exact_zero_rank
#print axioms exact_step
#print axioms exact_congr

end

end HigherReconstruction.KoszulExteriorCone

