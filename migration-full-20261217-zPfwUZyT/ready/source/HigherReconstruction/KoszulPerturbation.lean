import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NoncommRing

/-!
# Finite-filtration Koszul contraction

Reconstruction_of_Hypersurfaces.tex, Lemma 2.2, the two instances of
“by the same contraction argument” following the diagonal augmentation.

Proves the kernel contraction with a genuinely finite inverse. This does
not assume a comparison quasi-isomorphism; it derives the induced
cohomology equivalence from a surjective map and the filtered kernel data.
-/

namespace HigherReconstruction.KoszulPerturbation

section Inverse

variable {A : Type*} [Ring A]

/-- The finite geometric series, defined in a noncommutative ring. -/
def geo (a : A) : ℕ → A
  | 0 => 0
  | n + 1 => 1 + a * geo a n

theorem geo_left (a : A) (n : ℕ) : (1 - a) * geo a n = 1 - a ^ n := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    change (1 - a) * (1 + a * geo a n) = 1 - a ^ (n + 1)
    rw [mul_add, mul_one, ← mul_assoc,
      show (1 - a) * a = a * (1 - a) by noncomm_ring,
      mul_assoc, ih, pow_succ']
    noncomm_ring

theorem geo_commute (d a : A) (h : d * a = a * d) (n : ℕ) :
    d * geo a n = geo a n * d := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    change d * (1 + a * geo a n) = (1 + a * geo a n) * d
    rw [mul_add, add_mul, mul_one, one_mul, ← mul_assoc, h, mul_assoc, ih, mul_assoc]

theorem corrective_inverse {d h N : A} {n : ℕ}
    (square : d * d = 0) (raw : d * h + h * d = 1 + N) (zero : N ^ n = 0) :
    d * (h * geo (-N) n) + (h * geo (-N) n) * d = 1 := by
  have eq : d * (d * h + h * d) = (d * h + h * d) * d := by
    simp only [mul_add, add_mul]
    rw [← mul_assoc d d h, square, zero_mul, mul_assoc h d d, square, mul_zero,
      zero_add, add_zero, mul_assoc]
  have comm : d * N = N * d := by
    rw [raw, mul_add, add_mul, one_mul, mul_one] at eq
    exact add_left_cancel eq
  have comm' : d * (-N) = (-N) * d := by rw [mul_neg, neg_mul, comm]
  have inverse : (1 + N) * geo (-N) n = 1 := by
    rw [← sub_neg_eq_add, geo_left, neg_pow, zero, mul_zero, sub_zero]
  rw [mul_assoc, ← geo_commute d (-N) comm' n, ← mul_assoc h d, ← mul_assoc d h,
    ← add_mul, raw, inverse]

end Inverse

section Kernel

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An operator strictly raising an exhaustive bounded filtration is
nilpotent. The filtration may be specified by exterior degree, without
any finite-dimensionality assumption on the vectors in a degree. -/
theorem nilpotent_of_raises (F : ℕ → Submodule R M) {n : ℕ}
    (top : F 0 = ⊤) (bot : F n = ⊥) (N : Module.End R M)
    (raising : ∀ j x, x ∈ F j → N x ∈ F (j + 1)) :
    N ^ n = 0 := by
  have mem (j : ℕ) (x : M) : (N ^ j) x ∈ F j := by
    induction j with
    | zero => simp [top]
    | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact raising j _ ih
  apply LinearMap.ext
  intro x
  have g := mem n x
  rw [bot, Submodule.mem_bot] at g
  exact g

/-- Replace a contraction for d₀ by one for d₀+p, without requiring p
itself to raise exterior degree or to square to zero. -/
theorem contract_with_perturbation
    (F : ℕ → Submodule R M) {n : ℕ} (top : F 0 = ⊤) (bot : F n = ⊥)
    (d₀ p h : Module.End R M)
    (square : (d₀ + p) * (d₀ + p) = 0)
    (contract : d₀ * h + h * d₀ = 1)
    (preserve : ∀ j x, x ∈ F j → p x ∈ F j)
    (raise : ∀ j x, x ∈ F j → h x ∈ F (j + 1)) :
    ∃ h' : Module.End R M, (d₀ + p) * h' + h' * (d₀ + p) = 1 := by
  set N := p * h + h * p with he
  have zero := nilpotent_of_raises F top bot N fun j x hx =>
    (F (j + 1)).add_mem (preserve _ _ (raise _ _ hx)) (raise _ _ (preserve _ _ hx))
  have z : (d₀ + p) * h + h * (d₀ + p) = 1 + N := by
    rw [he, ← contract]
    noncomm_ring
  exact ⟨h * geo (-N) n, corrective_inverse square z zero⟩

end Kernel

section Surjection

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Cohomology of the total square-zero operator. In the graded
application all operations are graded and qiso is read degreewise. -/
def boundary (d : Module.End R M) : Submodule R (LinearMap.ker d) where
  carrier := {z | ∃ x : M, d x = z.val}
  zero_mem' := ⟨0, map_zero d⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
  smul_mem' := by
    rintro r x ⟨a, ha⟩
    exact ⟨r • a, by rw [map_smul, ha]; rfl⟩

abbrev Cohomology (d : Module.End R M) := LinearMap.ker d ⧸ boundary d

/-- An ordinary linear chain map. -/
structure ChainArrow (d : Module.End R M) (e : Module.End R N) where
  p : M →ₗ[R] N
  comm : ∀ x, p (d x) = e (p x)

namespace ChainArrow

variable {d : Module.End R M} {e : Module.End R N} (P : ChainArrow d e)

def onCycles : LinearMap.ker d →ₗ[R] LinearMap.ker e where
  toFun x := ⟨P.p x.val, by
    change e (P.p x.val) = 0
    rw [← P.comm, show d x.val = 0 from x.property, map_zero]⟩
  map_add' x y := Subtype.ext (map_add P.p x.val y.val)
  map_smul' r x := Subtype.ext (map_smul P.p r x.val)

theorem onBoundaries : boundary d ≤ (boundary e).comap P.onCycles := by
  rintro z ⟨x, hx⟩
  exact ⟨P.p x, by rw [← P.comm, hx]; rfl⟩

def onH : Cohomology d →ₗ[R] Cohomology e :=
  (boundary d).mapQ (boundary e) P.onCycles P.onBoundaries

def kernelD : Module.End R (LinearMap.ker P.p) where
  toFun x := ⟨d x.val, by change P.p (d x.val) = 0; rw [P.comm, x.property, map_zero]⟩
  map_add' x y := Subtype.ext (map_add d x.val y.val)
  map_smul' r x := Subtype.ext (map_smul d r x.val)

theorem onH_surj (onto : Function.Surjective P.p)
    (sq : d * d = 0)
    (acyclic : ∀ x : LinearMap.ker P.p, P.kernelD x = 0 →
      ∃ y : LinearMap.ker P.p, P.kernelD y = x) :
    Function.Surjective P.onH := by
  intro c
  induction c using Submodule.Quotient.induction_on with
  | _ z =>
    obtain ⟨x, hx⟩ := onto z.val
    have hd : P.p (d x) = 0 := by rw [P.comm, hx]; exact z.property
    let v : LinearMap.ker P.p := ⟨d x, hd⟩
    have hc : P.kernelD v = 0 := by
      apply Subtype.ext
      exact DFunLike.congr_fun sq x
    obtain ⟨w, hw⟩ := acyclic v hc
    have hw' : d w.val = d x := congrArg Subtype.val hw
    have hk : d (x - w.val) = 0 := by rw [map_sub, hw', sub_self]
    refine ⟨Submodule.Quotient.mk ⟨x - w.val, hk⟩, ?_⟩
    rw [onH, Submodule.mapQ_apply]
    congr 1
    apply Subtype.ext
    change P.p (x - w.val) = z.val
    rw [map_sub, hx, w.property, sub_zero]

theorem onH_inj (onto : Function.Surjective P.p)
    (sq : d * d = 0)
    (acyclic : ∀ x : LinearMap.ker P.p, P.kernelD x = 0 →
      ∃ y : LinearMap.ker P.p, P.kernelD y = x) :
    Function.Injective P.onH := by
  intro c c'
  induction c using Submodule.Quotient.induction_on with
  | _ z =>
    induction c' using Submodule.Quotient.induction_on with
    | _ z' =>
      intro he
      rw [onH, Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at he
      obtain ⟨y, hy⟩ := he
      obtain ⟨x, hx⟩ := onto y
      have hα : P.p (z.val - z'.val - d x) = 0 := by
        rw [map_sub, map_sub, P.comm, hx]
        exact sub_eq_zero.mpr hy.symm
      let v : LinearMap.ker P.p := ⟨z.val - z'.val - d x, hα⟩
      have hc : P.kernelD v = 0 := by
        have hdx := DFunLike.congr_fun sq x
        apply Subtype.ext
        change d (z.val - z'.val - d x) = 0
        rw [map_sub, map_sub, show d z.val = 0 from z.property,
          show d z'.val = 0 from z'.property, ← Module.End.mul_apply, hdx]
        simp
      obtain ⟨w, hw⟩ := acyclic v hc
      rw [Submodule.Quotient.eq]
      refine ⟨w.val + x, ?_⟩
      have h : d w.val = z.val - z'.val - d x := congrArg Subtype.val hw
      change d (w.val + x) = z.val - z'.val
      rw [map_add, h, sub_add_cancel]

/-- The filtered kernel itself is contracted, so the augmentation is a
quasi-isomorphism. No external “kernel acyclic” or “augmentation qiso”
argument occurs in the type of this theorem. -/
noncomputable def equivalence_of_filtered_kernel
    (onto : Function.Surjective P.p) (sq : d * d = 0)
    (F : ℕ → Submodule R (LinearMap.ker P.p)) {n : ℕ}
    (top : F 0 = ⊤) (bot : F n = ⊥)
    (d₀ p h : Module.End R (LinearMap.ker P.p))
    (decompose : d₀ + p = P.kernelD)
    (contract : d₀ * h + h * d₀ = 1)
    (preserve : ∀ j x, x ∈ F j → p x ∈ F j)
    (raise : ∀ j x, x ∈ F j → h x ∈ F (j + 1)) :
    Cohomology d ≃ₗ[R] Cohomology e := by
  have square : (d₀ + p) * (d₀ + p) = 0 := by
    rw [decompose]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun sq x.val
  have exactness (x : LinearMap.ker P.p) (hx : P.kernelD x = 0) :
      ∃ y, P.kernelD y = x := by
    obtain ⟨h', hh⟩ := contract_with_perturbation F top bot d₀ p h
      square contract preserve raise
    rw [decompose] at hh
    refine ⟨h' x, ?_⟩
    have he := DFunLike.congr_fun hh x
    change P.kernelD (h' x) + h' (P.kernelD x) = x at he
    simpa only [hx, map_zero, add_zero] using he
  exact LinearEquiv.ofBijective P.onH ⟨P.onH_inj onto sq exactness, P.onH_surj onto sq exactness⟩

end ChainArrow
end Surjection

#print axioms corrective_inverse
#print axioms contract_with_perturbation
#print axioms ChainArrow.equivalence_of_filtered_kernel

end HigherReconstruction.KoszulPerturbation
