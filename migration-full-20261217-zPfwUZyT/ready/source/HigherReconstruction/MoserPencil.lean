import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The actual finite exceptional set of a jet pencil

This is the coordinate linear algebra used in manuscript §7.2. It proves
cofiniteness and an explicit local right inverse for polynomial matrices
(in particular affine-linear pencils). It does not assume a constant-rank
criterion, holomorphic integration, or an orbit theorem.
-/

noncomputable section
namespace HigherReconstruction.Moser.Pencil

open Matrix Polynomial
open scoped Matrix

variable {k o i : Type*} [Field k] [Fintype o] [DecidableEq o] [Fintype i]

/-- Evaluate each entry of the polynomial pencil at a scalar. -/
def atParam (A : Matrix o i k[X]) (t : k) : Matrix o i k :=
  A.map (Polynomial.evalRingHom t)

omit [Fintype o] in
/-- Every surjective rectangular matrix has a right inverse: choose a
preimage of each output basis vector. This applies also to zero output rank. -/
theorem rightInverse_of_surj (A : Matrix o i k)
    (surj : Function.Surjective (fun x : i → k => A *ᵥ x)) :
    ∃ B : Matrix i o k, A * B = 1 := by
  classical
  let c : o → i → k := fun j => Classical.choose (surj (fun z => if z = j then 1 else 0))
  have hc (j : o) : A *ᵥ c j = fun z => if z = j then 1 else 0 :=
    Classical.choose_spec (surj (fun z => if z = j then 1 else 0))
  refine ⟨fun z j => c j z, ?_⟩
  ext x j
  change (A *ᵥ c j) x = (1 : Matrix o o k) x j
  rw [hc]
  exact Matrix.one_apply.symm

theorem surj_of_rightInverse {A : Matrix o i k} {B : Matrix i o k}
    (ident : A * B = 1) : Function.Surjective (fun x : i → k => A *ᵥ x) := by
  intro y
  refine ⟨B *ᵥ y, ?_⟩
  change A *ᵥ (B *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, ident, Matrix.one_mulVec]

/-- Freeze a section at the good point. The resulting square polynomial
matrix need not be a coordinate minor, but its determinant gives the same
constructive open chart for the right inverse. -/
def sectionDet (A : Matrix o i k[X]) (B : Matrix i o k) : k[X] :=
  (A * B.map Polynomial.C).det

theorem eval_sectionDet (A : Matrix o i k[X]) (B : Matrix i o k) (t : k) :
    (sectionDet A B).eval t = (atParam A t * B).det := by
  classical
  change Polynomial.evalRingHom t (A * B.map Polynomial.C).det = _
  rw [RingHom.map_det]
  change ((A * B.map Polynomial.C).map (Polynomial.evalRingHom t)).det = _
  rw [Matrix.map_mul]
  have h : (B.map Polynomial.C).map (Polynomial.evalRingHom t) = B := by
    ext x y
    simp
  rw [h]
  rfl

def chartSection (A : Matrix o i k[X]) (B : Matrix i o k) (t : k) : Matrix i o k :=
  B * (atParam A t * B)⁻¹

theorem chartSection_right (A : Matrix o i k[X]) (B : Matrix i o k) {t : k}
    (good : (sectionDet A B).eval t ≠ 0) :
    atParam A t * chartSection A B t = 1 := by
  have hd : IsUnit (atParam A t * B).det := isUnit_iff_ne_zero.mpr (by
    simpa only [eval_sectionDet] using good)
  rw [chartSection, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd]

/-- The bad parameters of the actual linear map are contained in the
finite root set of a polynomial nonzero at a prescribed good point. -/
theorem exception_finite (A : Matrix o i k[X]) {t₀ : k}
    (at_good : Function.Surjective (fun x : i → k => atParam A t₀ *ᵥ x)) :
    ∃ p : k[X], p.eval t₀ = 1 ∧
      {t : k | ¬ Function.Surjective (fun x : i → k => atParam A t *ᵥ x)} ⊆ p.rootSet k ∧
      (p.rootSet k).Finite := by
  obtain ⟨B, hB⟩ := rightInverse_of_surj (atParam A t₀) at_good
  let p := sectionDet A B
  have hn : p.eval t₀ = 1 := by
    change (sectionDet A B).eval t₀ = 1
    rw [eval_sectionDet, hB, Matrix.det_one]
  have hn' : p ≠ 0 := by
    intro he
    rw [he, Polynomial.eval_zero] at hn
    exact zero_ne_one hn
  refine ⟨p, hn, ?_, Polynomial.rootSet_finite p k⟩
  intro t ht
  refine (Polynomial.mem_rootSet_of_ne hn').2 ?_
  by_contra good
  exact ht (surj_of_rightInverse (chartSection_right A B good))

/-- Concrete affine pencil with both endpoint tangent spaces already
coordinatized by a common output space. -/
def affine (A₀ A₁ : Matrix o i k) : Matrix o i k[X] :=
  fun x y => (1 - X) * C (A₀ x y) + X * C (A₁ x y)

omit [Fintype o] [DecidableEq o] [Fintype i] in
theorem affine_at (A₀ A₁ : Matrix o i k) (t : k) :
    atParam (affine A₀ A₁) t = (1-t) • A₀ + t • A₁ := by
  ext x y
  simp [atParam, affine, Matrix.smul_apply, smul_eq_mul]
  ring

omit [Fintype o] [DecidableEq o] [Fintype i] in
theorem affine_endpoints (A₀ A₁ : Matrix o i k) :
    atParam (affine A₀ A₁) 0 = A₀ ∧ atParam (affine A₀ A₁) 1 = A₁ := by
  simp [affine_at]

theorem affine_cofinite (A₀ A₁ : Matrix o i k)
    (at₀ : Function.Surjective (fun x : i → k => A₀ *ᵥ x))
    (at₁ : Function.Surjective (fun x : i → k => A₁ *ᵥ x)) :
    ∃ U : Set k, Uᶜ.Finite ∧ 0 ∈ U ∧ 1 ∈ U ∧
      ∀ t ∈ U, Function.Surjective
        (fun x : i → k => atParam (affine A₀ A₁) t *ᵥ x) := by
  obtain ⟨p, _, sub, hp⟩ := exception_finite (affine A₀ A₁) (t₀ := 0) (by
    rw [(affine_endpoints A₀ A₁).1]; exact at₀)
  refine ⟨{t | Function.Surjective (fun x : i → k => atParam (affine A₀ A₁) t *ᵥ x)},
    hp.subset sub, ?_, ?_, fun _ ht => ht⟩
  · change Function.Surjective (fun x : i → k => atParam (affine A₀ A₁) 0 *ᵥ x)
    rwa [(affine_endpoints A₀ A₁).1]
  · change Function.Surjective (fun x : i → k => atParam (affine A₀ A₁) 1 *ᵥ x)
    rwa [(affine_endpoints A₀ A₁).2]

/-- Polynomial numerators for the actual right section, with a single
denominator nonvanishing on its open chart. -/
def sectionNumerator (A : Matrix o i k[X]) (B : Matrix i o k) : Matrix i o k[X] :=
  B.map Polynomial.C * (A * B.map Polynomial.C).adjugate

theorem eval_sectionNumerator (A : Matrix o i k[X]) (B : Matrix i o k) (t : k) :
    atParam (sectionNumerator A B) t = B * (atParam A t * B).adjugate := by
  classical
  let ev := Polynomial.evalRingHom t
  have h : (B.map Polynomial.C).map ev = B := by
    ext x y
    simp [ev]
  change (B.map Polynomial.C * (A * B.map Polynomial.C).adjugate).map ev = _
  rw [Matrix.map_mul, h]
  change B * ev.mapMatrix (A * B.map Polynomial.C).adjugate = _
  rw [RingHom.map_adjugate]
  change B * ((A * B.map Polynomial.C).map ev).adjugate = _
  rw [Matrix.map_mul, h]
  rfl

theorem chartSection_quotient (A : Matrix o i k[X]) (B : Matrix i o k)
    (t : k) (x : i) (y : o) :
    chartSection A B t x y =
      ((sectionNumerator A B x y).eval t) / (sectionDet A B).eval t := by
  have e := congrArg (fun M : Matrix i o k => M x y) (eval_sectionNumerator A B t)
  change (sectionNumerator A B x y).eval t = _ at e
  rw [e, eval_sectionDet, chartSection, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]
  simp [div_eq_mul_inv, mul_comm, Matrix.smul_apply, smul_eq_mul]

#print axioms rightInverse_of_surj
#print axioms eval_sectionDet
#print axioms chartSection_right
#print axioms exception_finite
#print axioms affine_cofinite
#print axioms chartSection_quotient

end HigherReconstruction.Moser.Pencil
